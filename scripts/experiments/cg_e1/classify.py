## @package scripts.experiments.cg_e1.classify
#  Partition unresolved sites without consulting ownership or Code2Flow.
#  独立分类，不以归属分析或对照工具作为真值。

import ast
import sys

from capture import CACHE, OUT, inventory, is_test, lines, read, records
from evidence import Evidence, _binding, builtin, dotted, segment


def classify(db, call, reason):
    expr = call.func
    scope = call.scope
    name = dotted(expr)
    head = name.split(".")[0]
    owner = _binding(scope, head) if head else None
    leaf = getattr(expr, "attr", getattr(expr, "id", ""))
    span = call.span.coordinates
    path = call.span.file_path
    tags = []
    trace = []
    row = dict(
        caller=scope.owner.fqn,
        file=path,
        span=span,
        original_reason=reason,
        expression=segment(db.text[path], span),
        leaf=leaf,
        test=is_test(path),
        tags=tags,
        trace=trace,
    )
    if owner:
        tags.extend(db.import_info[owner].get(head, []))
        if head in owner.blocked:
            tags.append("shadow_or_write")
    if head in call.hidden:
        return finish(row, "U12", "LX", "comprehension mask", "low")
    target = db.lookup(scope, name, trace) if name else None
    paths = [t for t in trace if "." in t]
    if paths:
        if len(paths) > 1:
            tags.append("reexport")
        if any(p.rpartition(".")[0] == db.lib for p in paths):
            tags.append("package_root")
        if any(p.startswith(db.lib + "._libs.") for p in paths):
            return finish(row, "U11", "L0", "extension namespace", "medium")
    if target and target.kind == "class":
        row["class_target"] = target.owner.fqn
        row["constructor"] = db.constructor(target)
        return finish(row, "U3", "LX", "indexed class", "medium" if "star" in trace else "high")
    if target and target.kind == "function" and not db.getter(target):
        strict = (
            owner.kind == "module"
            and owner.direct.get(head, 10**9) < span[0]
            and not owner.wildcard_blocks(head)
            and (not db.nodes[target].decorator_list or target.descriptor == "class")
        )
        return finish(
            row,
            "U4",
            "L1",
            "indexed import chain",
            "high" if strict else "medium",
            [target],
            "imports" if strict else None,
        )
    if paths and owner and head not in owner.blocked and not owner.wildcard_blocks(head):
        first = paths[0].split(".")[0]
        if first not in db.roots and first != db.lib:
            return finish(row, "U2", "L0", "explicit non-project root", "medium")
        if any(p.startswith(db.lib + ".") for p in paths):
            if "rebound" in trace or "cycle_or_limit" in trace:
                return finish(row, "U4", "L5", "unstable internal import", "low")
            return finish(row, "U12", "LX", "unproved internal path", "low")
    if isinstance(expr, ast.Name):
        if not owner and builtin(head):
            return finish(row, "U1", "L0", "unshadowed builtin name", "high")
        if owner and head in db.params.get(owner, []):
            return finish(row, "U10", "L4", "callable parameter", "medium")
        if owner and head in db.assign[owner]:
            val = db.assign[owner][head].value
            if isinstance(val, ast.Lambda):
                return finish(row, "U10", "L3", "lambda binding", "medium")
            if isinstance(val, ast.Call):
                return finish(row, "U10", "L4", "result used as callable", "low")
        return finish(row, "U12", "LX", "unproved bare name", "low")
    if isinstance(expr, (ast.Call, ast.Subscript)):
        return finish(
            row,
            "U10",
            "L4" if isinstance(expr, ast.Call) else "L5",
            "returned or indexed callable",
            "medium",
        )
    if not isinstance(expr, ast.Attribute):
        return finish(row, "U12", "LX", "unsupported expression", "low")
    rec = expr.value
    if isinstance(rec, ast.Call):
        if (
            dotted(rec.func) == "super"
            and not _binding(scope, "super")
            and scope.parent.kind == "class"
        ):
            return hierarchy(db, row, scope.parent, leaf, True, not rec.args and not rec.keywords)
        cls = db.lookup(scope, dotted(rec.func), [])
        if cls and cls.kind == "class":
            return instances(db, row, [cls], leaf, "inline")
        return finish(row, "U9", "L4", "call result receiver", "medium")
    if isinstance(rec, ast.Name):
        if owner and owner.receiver == head:
            return hierarchy(db, row, owner.parent, leaf, False, True)
        if owner and head in db.params.get(owner, []):
            if owner.parent.kind == "class" and db.params[owner][0] == head:
                tags.extend(
                    dotted(d.func if isinstance(d, ast.Call) else d)
                    for d in db.nodes[owner].decorator_list
                )
                tags.append("uncertain_first_parameter")
                if owner.descriptor == "unknown" and db.writes[owner][head] == 0:
                    return hierarchy(db, row, owner.parent, leaf, False, False)
            return finish(row, "U7", "L4", "parameter receiver", "medium")
        if owner and head in db.assign[owner]:
            mode, classes = db.local_origin(owner, head, span[0])
            tags.append(mode)
            if classes:
                return instances(db, row, classes, leaf, mode)
            if mode == "literal":
                return finish(row, "U1", "L0", "locally bound literal", "medium")
            if mode == "factory_or_call":
                return finish(row, "U9", "L4", "local result of call", "low")
            return finish(row, "U12", "L3", "local value uncertain", "low")
    if isinstance(rec, ast.Attribute):
        return finish(row, "U8", "L4", "attribute receiver", "medium")
    if isinstance(rec, (ast.List, ast.Dict, ast.Tuple, ast.Set, ast.Constant)):
        return finish(row, "U1", "L0", "literal receiver", "high")
    return finish(row, "U12", "LX", "unproved receiver", "low")


def hierarchy(db, row, cls, name, skip, stable):
    tags = row["tags"]
    order = db.mro(cls)
    tags.append("super" if skip else "lexical")
    tags.append("multiple" if len(db.class_bases[cls]) > 1 else "single_or_root")
    if not order:
        tags.append("incomplete_mro")
    direct = db.direct(cls, name)
    if direct and db.getter(direct) and not skip:
        return finish(row, "U8", "L4", "property result, exclude getter", "medium")
    method = db.member(cls, name, skip)
    if not method:
        if not skip and not direct:
            return finish(row, "U12", "L5", "no static member proof", "low")
        return finish(row, "U5" if skip else "U12", "LX", "unproved dispatch", "low")
    tags.append(method.descriptor)
    row["mro"] = [c.owner.fqn for c in order]
    tags.append("direct_member" if method.parent == cls else "base_member")
    if method.parent in order and order.index(method.parent) > 1:
        tags.append("deep_mro")
    if skip and direct:
        tags.append("override")
    if any(name in sub.children for sub in db.subs[cls]):
        tags.append("known_subclass_override")
    if any("abstract" in dotted(d) for d in db.nodes[method].decorator_list):
        tags.append("abstract")
    ok = stable and bool(order) and method.descriptor != "unknown" and "abstract" not in tags
    if method.parent == cls:
        return finish(row, "U12", "L2", "decorated direct receiver", "medium", [method])
    return finish(
        row,
        "U5",
        "L2" if stable else "L4",
        "source MRO",
        "high" if ok else "medium",
        [method],
        "hierarchy" if ok else None,
    )


def instances(db, row, classes, name, mode):
    row["receiver_classes"] = [c.owner.fqn for c in classes]
    targets = list(dict.fromkeys(filter(None, (db.member(c, name) for c in classes))))
    ok = (
        mode in ("inline", "direct", "alias")
        and len(classes) == len(targets) == 1
        and bool(db.mro(classes[0]))
        and targets[0].descriptor != "unknown"
        and not db.nodes[classes[0]].decorator_list
        and not db.member(classes[0], "__new__")
    )
    if mode not in row["tags"]:
        row["tags"].append(mode)
    return finish(
        row,
        "U6",
        "L3",
        "local construction " + mode,
        "high" if ok else "medium",
        targets,
        "instances" if ok else None,
    )


def finish(row, category, level, reason, confidence, targets=(), admit=None):
    row.update(
        category=category,
        level=level,
        evidence=reason,
        confidence=confidence,
        admit=admit,
        candidate_targets=[t.owner.fqn for t in targets],
        target_keys=[
            [t.owner.span.file_path, t.owner.qualname, t.owner.span.lineno] for t in targets
        ],
    )
    return row


def audit(root, lib, files=None, hashes=None, native=None):
    paths = (
        files
        if files is not None
        else sorted(p.relative_to(root).as_posix() for p in root.rglob("*.py"))
    )
    db = Evidence(root, paths, lib, hashes)
    for call in db.calls:
        key = (call.span.file_path, call.span.coordinates, call.scope.owner.span.coordinates)
        if native is not None:
            if key not in native:
                continue
            i, reason = native.pop(key)
        else:
            site = db.resolver.resolve(call)
            if site.targets:
                continue
            i, reason = None, site.reason
        row = classify(db, call, reason)
        row["caller_id"] = i
        yield row
    assert not native


def run(lib):
    root, _, _, files = inventory(lib)
    snapshot = read(OUT / (lib + "_input.json"))
    assert files == snapshot["files"]
    defs = list(records(CACHE / (lib + ".defs")))
    native = {
        (defs[i][0], tuple(sp), tuple(defs[i][3])): (i, r)
        for i, sp, status, r, _ in records(CACHE / (lib + ".sites"))
        if status == "unresolved"
    }
    assert len(native) == snapshot["metrics"]["all"]["unresolved"]
    lines(CACHE / (lib + ".raw"), audit(root, lib, files, snapshot["decoded_sha256"], native))


if __name__ == "__main__":
    for name in sys.argv[1:]:
        run(name)
