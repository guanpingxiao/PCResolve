## @package scripts.experiments.cg_e1.evidence
#  Read source evidence independently from native classification.
#  独立提取源码证据，保留静态推断边界。

import ast
import builtins
from collections import Counter, defaultdict
from functools import lru_cache

from pcresolve.callgraph.collect import Collection
from pcresolve.callgraph.resolve import Resolver, _binding
from pcresolve.facts.import_facts import resolve_relative_module
from pcresolve.frontend.source_snapshot import FLOW_MODULES, ModuleIndex
from pcresolve.callgraph.analyzer import _SOURCE
from pcresolve.frontend.source_snapshot import SourceStore
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimits


def dotted(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Attribute):
        head = dotted(node.value)
        return head + "." + node.attr if head else ""
    return ""


def local_nodes(body):
    stack = list(body)
    while stack:
        node = stack.pop()
        yield node
        if not isinstance(
            node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef, ast.Lambda)
        ):
            stack.extend(ast.iter_child_nodes(node))


def segment(text, span):
    a, b, c, d = span
    if a == c:
        return text[a - 1][b:d].decode()
    return (text[a - 1][b:] + b"".join(text[a : c - 1]) + text[c - 1][:d]).decode()


class Evidence(Collection):
    def __init__(self, root, paths, lib, hashes=None):
        super().__init__()
        self.lib = lib
        self.nodes = {}
        self.text = {}
        self.by_path = {}
        self.stars = defaultdict(list)
        self.exports = {}
        self.import_info = defaultdict(dict)
        self.assign = defaultdict(dict)
        self.writes = defaultdict(Counter)
        self.params = {}
        self.bases = {}
        self.mro = lru_cache(None)(self.mro)

        budget = AnalysisBudget(AnalysisLimits())
        paths = {str(root / p): p for p in paths}
        entries = ModuleIndex.build(paths, (str(root),), FLOW_MODULES)
        for entry in entries.entries:
            path = paths[entry.file_path]
            doc = SourceStore().read_document(entry.file_path, _SOURCE)
            if doc.error:
                assert not hashes or path not in hashes
                continue
            if hashes is not None:
                assert hashes[path] == doc.sha256
            self.text[path] = [s + b"\n" for s in doc.text.encode().split(b"\n")]
            self.collect(doc.tree, entry, path, budget)
            scope = self.modules[entry.module_name][-1]
            self.nodes[scope] = doc.tree
            self.by_path[path] = scope
            self.inspect(scope, doc.tree, entry)
        self.resolver = Resolver(self)
        self.modules_by_name = {m: v[0] for m, v in self.modules.items() if len(v) == 1}
        self.roots = {m.split(".")[0] for m in self.modules}
        self.class_bases = {}
        self.subs = defaultdict(set)
        for body, bases in self.bases.items():
            parents = []
            for base in bases:
                if base == "object":
                    continue
                target = self.lookup(body.parent, base, []) if base else None
                if not target or target.kind != "class":
                    parents.append(None)
                else:
                    parents.append(target)
                    self.subs[target].add(body)
            self.class_bases[body] = parents

    def _define(self, parent, node, span):
        body = super()._define(parent, node, span)
        self.nodes[body] = node
        self.inspect(body, node, None)
        if body.kind == "class":
            self.bases[body] = [dotted(b) for b in node.bases] + [""] * len(node.keywords)
        else:
            args = node.args
            self.params[body] = [a.arg for a in args.posonlyargs + args.args + args.kwonlyargs]
        return body

    def inspect(self, scope, node, entry):
        top = set(node.body)
        for stmt in local_nodes(node.body):
            if isinstance(stmt, ast.Name) and not isinstance(stmt.ctx, ast.Load):
                self.writes[scope][stmt.id] += 1
            if isinstance(stmt, (ast.ImportFrom, ast.Import)):
                for item in stmt.names:
                    name = item.asname or item.name.split(".")[0]
                    tags = ["explicit"]
                    if item.asname:
                        tags.append(
                            "module_alias" if isinstance(stmt, ast.Import) else "from_alias"
                        )
                    if getattr(stmt, "level", 0):
                        tags.append("relative")
                    if stmt not in top:
                        tags.append("conditional_or_nested")
                    self.import_info[scope][name] = tags
                    if item.name == "*" and entry:
                        base = resolve_relative_module(
                            scope.module, entry.is_package, stmt.module, stmt.level
                        )
                        self.stars[scope].append((stmt.lineno, base, stmt in top))
            if stmt not in top or not isinstance(stmt, ast.Assign) or len(stmt.targets) != 1:
                continue
            if not isinstance(stmt.targets[0], ast.Name):
                continue
            name = stmt.targets[0].id
            self.assign[scope][name] = stmt
            if name == "__all__":
                try:
                    values = ast.literal_eval(stmt.value)
                    if isinstance(values, (list, tuple)) and all(
                        isinstance(v, str) for v in values
                    ):
                        self.exports[scope] = set(values)
                except (ValueError, TypeError):
                    pass

    def direct(self, scope, name):
        choices = scope.children.get(name, [])
        if len(choices) == 1 and name not in scope.blocked:
            return self.bodies[choices[0]]

    def lookup(self, scope, name, trace):
        head, _, rest = name.partition(".")
        binding = _binding(scope, head)
        if not binding or head in binding.blocked:
            return None
        if head in binding.imports:
            path = binding.imports[head] + ("." + rest if rest else "")
            return self.resolve(path, trace)
        return self.direct(binding, head) if not rest else None

    def resolve(self, path, trace):
        if path in trace or len(trace) > 32:
            trace.append("cycle_or_limit")
            return None
        trace.append(path)
        parts = path.split(".")
        for j in range(len(parts) - 1, 0, -1):
            mod = ".".join(parts[:j])
            if mod in self.modules_by_name:
                break
        else:
            return None
        scope = self.modules_by_name[mod]
        name = parts[j]
        suffix = "".join("." + p for p in parts[j + 1 :])
        if name in scope.blocked:
            trace.append("rebound")
            return None
        if scope.wildcard_blocks(name):
            choices = set()
            for line, base, unconditional in self.stars[scope]:
                if line <= scope.direct.get(name, 0):
                    continue
                ref = self.modules_by_name.get(base)
                if not ref or not unconditional:
                    trace.append("unknown_star")
                    return None
                if ref in self.exports:
                    visible = name in self.exports[ref]
                elif "__all__" in ref.blocked:
                    trace.append("unknown_all")
                    return None
                elif ref.last_star:
                    refs = [self.modules_by_name.get(b) for _, b, _ in self.stars[ref]]
                    if any(r not in self.exports for r in refs):
                        trace.append("unknown_star")
                        return None
                    visible = not name.startswith("_") and (
                        name in ref.direct or any(name in self.exports[r] for r in refs)
                    )
                else:
                    visible = not name.startswith("_") and (
                        name in ref.direct or name in ref.blocked
                    )
                if visible:
                    choices.add(base + "." + name + suffix)
            trace.append("star")
            if len(choices) != 1:
                trace.append("star_conflict_or_missing")
                return None
            return self.resolve(next(iter(choices)), trace)
        if name not in scope.direct:
            trace.append("no_unconditional_binding")
            return None
        if name in scope.imports:
            return self.resolve(scope.imports[name] + suffix, trace)
        child = self.direct(scope, name)
        if not suffix:
            return child
        if child and child.kind == "class" and len(parts) == j + 2:
            return self.direct(child, parts[-1])
        return None

    # C3 is only used with a completely indexed source hierarchy.
    # 仅对可完整定位的源码层次执行 C3 合并。
    def mro(self, cls, active=()):
        if not cls or cls in active or len(active) > 32:
            return ()
        bases = self.class_bases[cls]
        seqs = [list(self.mro(b, active + (cls,))) for b in bases]
        if any(not s for s in seqs):
            return ()
        seqs.append(list(bases))
        result = [cls]
        while any(seqs):
            head = next(
                (s[0] for s in seqs if s and all(s[0] not in other[1:] for other in seqs)), None
            )
            if not head:
                return ()
            result.append(head)
            for s in seqs:
                if s and s[0] is head:
                    s.pop(0)
        return tuple(result)

    def member(self, cls, name, skip=False):
        order = self.mro(cls)
        for owner in order[1:] if skip else order or [cls]:
            if name in owner.blocked or name in owner.imports:
                break
            if name in owner.children:
                candidate = self.direct(owner, name)
                if candidate and candidate.kind == "function" and not self.getter(candidate):
                    return candidate
                break
        return None

    def getter(self, body):
        return any(
            dotted(d).split(".")[-1] in ("property", "cache_readonly", "cached_property")
            for d in self.nodes[body].decorator_list
        )

    def constructor(self, cls):
        result = {}
        for name in ("__init__", "__new__"):
            target = self.member(cls, name)
            result[name] = dict(
                direct=name in cls.children,
                origin=target.owner.fqn if target else None,
                inherited=bool(target and target.parent != cls),
            )
        result["mro_complete"] = bool(self.mro(cls))
        return result

    def local_origin(self, scope, name, line, seen=()):
        if name in seen or len(seen) > 8 or self.writes[scope][name] != 1:
            return "unstable", []
        stmt = self.assign[scope].get(name)
        if not stmt or stmt.end_lineno >= line:
            return "unordered", []
        expr = stmt.value
        if isinstance(expr, ast.Name):
            _, targets = self.local_origin(scope, expr.id, stmt.lineno, seen + (name,))
            return "alias", targets
        branch = isinstance(expr, ast.IfExp)
        values = [expr.body, expr.orelse] if branch else [expr]
        classes = []
        for node in values:
            if isinstance(node, ast.Call):
                cls = self.lookup(scope, dotted(node.func), [])
                if cls and cls.kind == "class":
                    classes.append(cls)
        if branch:
            return "conditional", classes
        if classes:
            return "direct", classes
        if isinstance(expr, ast.Call):
            return "factory_or_call", []
        if isinstance(expr, (ast.List, ast.Dict, ast.Set, ast.Tuple, ast.Constant)):
            return "literal", []
        return "other", []


def builtin(name):
    return name in vars(builtins) and not name.startswith("_")
