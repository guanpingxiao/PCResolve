## @package pcresolve.callgraph.resolve
#  Resolve call targets and implicit arguments.
#
#
#  Combine lexical evidence with bounded lookups in the shared definition index.
#  结合词法证据和共享定义索引中的有界查询解析调用。



import ast
from dataclasses import dataclass
from typing import Iterable, Optional

from pcresolve.facts.call_resolution import Candidates, DefinitionIndex

from .collect import Collection, Pending, Scope
from .hierarchy import OBJECT, Hierarchy
from .model import CallSite, CallTarget


## Sort source records with missing end positions after exact ones.
## 按源码位置排序，缺失结束位置的记录排在同起点精确记录之后。
#
#  @param item Definition or call site.
#  @return Stable source key.
def source_key(item):
    span = item.span
    return (span.file_path, span.lineno, span.col_offset, span.end_lineno is None,
            span.end_lineno or 0, span.end_col_offset or 0, getattr(item, 'qualname', ''))


## Collapse duplicate targets without choosing between conflicting bindings.
## 合并重复目标，绑定证据冲突时保留不确定性。
#
#  @param targets Candidate stream.
#  @return Ordered unique targets.
def merge_targets(targets: Iterable[CallTarget]) -> tuple[CallTarget, ...]:
    bindings = {}
    for target in targets:
        if bindings.setdefault(target.callee, target.binding) != target.binding:
            bindings[target.callee] = 'unknown'
    return tuple(CallTarget(d, bindings[d]) for d in sorted(bindings, key=source_key))


## Internal evidence for one dispatch, independent of the target count.
## 单次分派的内部证据，不以目标数量代替确定性。
@dataclass(frozen=True)
class Lookup:
    targets: tuple = ()
    reason: Optional[str] = None
    uncertain: bool = False
    creation: tuple = ()


## Find the closest lexical binding, skipping class dictionaries.
## 查找最近词法绑定，跳过类命名空间。
#
#  @param scope Caller scope.
#  @param name Root name.
#  @return Binding scope if present.
def _binding(scope: Scope, name: str):
    # A nested class statement evaluates bases in its enclosing class dictionary.
    # 嵌套类的基类表达式可使用外层类字典，方法体则跳过该字典。
    initial = scope
    while scope:
        if (scope is initial or scope.kind != 'class') and (
                name in scope.bound or name in scope.blocked or name in scope.children
                or name in scope.imports or scope.wildcard_blocks(name)):
            return scope
        scope = scope.parent
    return None


## Resolve one build without traversing any callee body.
## 解析单次构图中的调用，不沿边展开被调用方。
class Resolver:
    ## Prepare stable imports and exclude conflicted module bindings.
    ## 建立稳定导入表并排除有冲突的模块绑定。
    #
    #  @param data Collected module and body facts.
    #  @param budget Shared build budget.
    #  @return None
    def __init__(self, data: Collection, budget):
        self.data = data
        self.index = DefinitionIndex(data.records)
        for body in data.bodies.values():
            if body.kind != 'function' or body.parent.kind != 'class' or body.implicit_new:
                continue
            decorator = {'class': 'classmethod', 'none': 'staticmethod'}.get(body.descriptor)
            if decorator and (decorator in body.parent.children or decorator in body.parent.imports
                              or decorator in body.parent.blocked
                              or _binding(body.parent.parent, decorator)):
                body.descriptor = 'unknown'
                body.receiver = ''
        self.imports = {name: roots[0].imports for name, roots in data.modules.items()
                        if len(roots) == 1}
        self.import_cache = {}
        self.hierarchy = Hierarchy(data, self._base, self._named_class, budget)

    ## Reject ambiguous re-exports and missing alternatives in duplicate modules.
    ## 阻断冲突的再导出，以及重名模块中仅部分存在的目标。
    #
    #  @param qualified Import-backed name.
    #  @return Whether lookup can safely proceed.
    def _stable(self, qualified):
        module, _, name = qualified.rpartition('.')
        roots = self.data.modules.get(module, ())
        kinds = set()
        for root in roots:
            if name in root.blocked or root.wildcard_blocks(name):
                return False
            if len(roots) > 1 and name not in root.children:
                return False
            kinds.update(self.data.bodies[d].kind for d in root.children.get(name, ()))
        return len(kinds) <= 1

    ## Look up a module-level symbol through explicit imports only.
    ## 仅沿显式导入查找模块级符号。
    #
    #  @param path Qualified import name.
    #  @param kind Definition category.
    #  @return Module-level candidates or a boundary.
    def _imported(self, path, kind):
        key = (path, kind)
        if key in self.import_cache:
            return self.import_cache[key]
        found = self.index.qualified_candidates(
            [path], self.imports, kind=kind, qualified_guard=self._stable)
        # A dotted import must not accidentally expose a nested function.
        # 点分导入路径不能意外命中函数内部的定义。
        if found.matches:
            matches = tuple(d for d in found.matches if self.data.bodies[d].parent.kind == 'module')
            found = Candidates(matches, '' if matches else 'missing')
        self.import_cache[key] = found
        return found

    ## Look up a stable class name without following values or arbitrary attributes.
    ## 仅追踪稳定类名，不跟随变量值或任意属性。
    #
    #  @param context Lexical environment of the expression.
    #  @param expr Possible qualified class reference.
    #  @param hidden Comprehension masks.
    #  @return Unique class body, or None.
    def _class_ref(self, context, expr, hidden=()):
        attrs = []
        while isinstance(expr, ast.Attribute):
            attrs.append(expr.attr)
            expr = expr.value
        if not isinstance(expr, ast.Name) or expr.id in hidden:
            return None
        return self._named_class(context, expr.id, attrs)

    ## Resolve one possible class through a stable root binding.
    ## 沿稳定的根名称绑定查找类。
    #
    #  @param context Lexical environment.
    #  @param name Root name.
    #  @param attrs Attribute components, from leaf to root.
    #  @return Unique class body, or None.
    def _named_class(self, context, name, attrs=()):
        scope = _binding(context, name)
        if not scope or name in scope.blocked or scope.wildcard_blocks(name):
            return None
        if attrs and ((name, attrs[-1]) in scope.writes or (name, attrs[-1]) in context.writes):
            return None
        if name in scope.imports:
            path = '.'.join([scope.imports[name], *reversed(attrs)])
            cls = self._imported(path, 'class').unique
            return self.data.bodies.get(cls)
        definitions = scope.children.get(name, ())
        if not attrs and len(definitions) == 1:
            body = self.data.bodies[definitions[0]]
            if body.kind == 'class':
                return body
        return None

    ## Resolve direct bases where the class statement executes.
    ## 在类语句执行的环境中解析直接基类。
    #
    #  @param body Derived class scope.
    #  @param expr Base expression.
    #  @return Class body, builtin object sentinel or unknown boundary.
    def _base(self, body, expr):
        if (isinstance(expr, ast.Name) and expr.id == 'object'
                and not _binding(body.parent, 'object')):
            return OBJECT
        return self._class_ref(body.parent, expr)

    ## Resolve an inline class construction or a trusted zero-argument super receiver.
    ## 解析内联类构造或可信的零参数 super 接收者。
    #
    #  @param call Outer method call.
    #  @param expr Receiver call.
    #  @param name Requested method name.
    #  @return Method targets or a receiver boundary.
    def _call_receiver(self, call, expr, name):
        scope = call.scope
        if (isinstance(expr.func, ast.Name) and expr.func.id == 'super'
                and not expr.args and not expr.keywords and scope.receiver
                and 'super' not in call.hidden and not _binding(scope, 'super')):
            return self._members(scope, [scope.parent.owner], name,
                                 scope.descriptor == 'instance', skip=True)
        return self._instance(scope, expr.func, name, call.hidden)

    ## Keep the nominal member as a candidate when allocation may change the type.
    ## 分配过程可能改变类型时，仅将名义类型上的方法保留为候选。
    #
    #  @param scope Function containing both construction and use.
    #  @param expr Constructor reference.
    #  @param name Requested method.
    #  @param hidden Names masked at the inline construction.
    #  @return Instance dispatch or a boundary.
    def _instance(self, scope, expr, name, hidden=()):
        body = self._class_ref(scope, expr, hidden)
        if not body:
            return Lookup(reason='dynamic_receiver')
        result = self._members(scope, [body.owner], name, True)
        if not result.targets:
            return result
        allocation, boundary = self.hierarchy.find(scope, body, '__new__')
        if allocation:
            return Lookup(result.targets, 'custom_new', True)
        if boundary != 'missing' or body in self.hierarchy.custom_protocol:
            return Lookup(result.targets, 'class_protocol', True)
        return result

    ## Resolve methods without expanding dispatch to subclasses.
    ## 查找方法，不扩展到子类分派目标。
    #
    #  @param context Caller scope.
    #  @param classes Class definitions.
    #  @param name Member name.
    #  @param instance Whether access goes through an instance.
    #  @param lexical Mark observed overrides on lexical receivers.
    #  @param skip Start after the lexical class.
    #  @return Targets and optional boundary.
    def _members(self, context, classes, name, instance, lexical=False, skip=False):
        targets = []
        reason = 'lexical_receiver' if lexical else None
        for cls in classes:
            body = self.data.bodies[cls]
            methods, boundary = self.hierarchy.find(context, body, name, skip)
            if not methods:
                return Lookup(reason='shadowed' if boundary == 'shadowed' else 'dynamic_receiver')
            overrides = self.hierarchy.super_overrides if skip else self.hierarchy.overrides
            if (lexical or skip) and name in overrides.get(body, ()):
                reason = 'known_override'
            for method in methods:
                # Explicit class access leaves an ordinary first argument unbound.
                # 通过类显式访问普通方法时，首参由调用者提供。
                binding = method.descriptor
                if binding == 'instance' and not instance:
                    binding = 'none'
                targets.append(CallTarget(method.owner, binding))
        return Lookup(tuple(targets), reason, len(classes) > 1 or reason == 'known_override')

    ## Distinguish imported functions from methods of imported classes.
    ## 区分导入的函数和导入类的方法。
    #
    #  @param context Caller scope.
    #  @param prefix Import target.
    #  @param attrs Remaining attributes.
    #  @return Targets and optional reason.
    def _external(self, context, prefix, attrs):
        path = '.'.join([prefix] + attrs)
        if attrs and path.rpartition('.')[0] not in self.data.modules:
            classes = self._imported(path.rpartition('.')[0], 'class')
            if classes.matches:
                return self._members(context, classes.matches, attrs[-1], False)
            if classes.reason != 'missing':
                return Lookup(reason=classes.reason)
        found = self._imported(path, 'function')
        if found.matches:
            return self._functions(context, found.matches)
        if found.reason != 'missing':
            return Lookup(reason=found.reason)
        classes = self._imported(path, 'class')
        if classes.matches:
            return self._construct(context, classes.matches)
        indexed = path.rpartition('.')[0] in self.data.modules
        return Lookup(reason='unknown' if indexed else 'outside_scope')

    ## Keep creation and initialization separate from competing implementations.
    ## 将创建、初始化两个阶段与同阶段的备选实现分开。
    #
    #  @param context Caller scope.
    #  @param classes Visible class definitions.
    #  @return Supported constructor stages and any remaining uncertainty.
    def _construct(self, context, classes):
        creation, initialization = [], []
        reason = 'multiple_targets' if len(classes) > 1 else None
        for cls in classes:
            body = self.data.bodies[cls]
            if body in self.hierarchy.custom_protocol:
                reason = reason or 'class_protocol'
            for name, binding, stage in (('__new__', 'class', creation),
                                         ('__init__', 'instance', initialization)):
                methods, boundary = self.hierarchy.find(context, body, name)
                if boundary and boundary != 'missing':
                    reason = reason or boundary
                stage.extend(CallTarget(m.owner, binding) for m in methods)
        if not creation and not initialization:
            return Lookup(reason=reason or 'unknown')
        return Lookup(tuple(initialization), reason, bool(reason), tuple(creation))

    ## Dispatch a lexical call only if all visible definitions agree on its kind.
    ## 仅在可见定义种类一致时解析词法调用。
    #
    #  @param context Caller scope.
    #  @param definitions Visible definitions.
    #  @return Targets and optional reason.
    def _functions(self, context, definitions):
        if all(self.data.bodies[d].kind == 'class' for d in definitions):
            return self._construct(context, definitions)
        if any(self.data.bodies[d].kind != 'function' for d in definitions):
            return Lookup(reason='unknown')
        return Lookup(tuple(CallTarget(d, 'none') for d in definitions))

    ## Resolve a name and its attribute chain within the caller's lexical context.
    ## 在调用方的词法环境内解析名称及属性链。
    #
    #  @param call Pending call site.
    #  @return Targets and optional reason.
    def _lookup(self, call):
        expr, attrs = call.func, []
        while isinstance(expr, ast.Attribute):
            attrs.append(expr.attr)
            expr = expr.value
        attrs.reverse()
        if isinstance(expr, ast.Call) and len(attrs) == 1:
            return self._call_receiver(call, expr, attrs[0])
        if not isinstance(expr, ast.Name):
            return Lookup(reason='dynamic_receiver' if attrs else 'unknown')
        name = expr.id
        if name in call.hidden:
            return Lookup(reason='shadowed')
        scope = _binding(call.scope, name)
        if not scope:
            return Lookup(reason='dynamic_receiver' if attrs else 'unknown')
        if attrs and ((name, attrs[0]) in call.scope.writes or (name, attrs[0]) in scope.writes):
            return Lookup(reason='shadowed')
        if scope.receiver == name and not scope.implicit_new and len(attrs) == 1:
            return self._members(call.scope, [scope.parent.owner], attrs[0],
                                 scope.descriptor == 'instance', lexical=True)
        if (scope is call.scope and len(attrs) == 1 and name in scope.instances
                and name not in scope.imports and name not in scope.children):
            position, constructor = scope.instances[name]
            if position[0] == call.position[0] and position[1] < call.position[1]:
                return self._instance(scope, constructor, attrs[0])
        if name in scope.blocked or scope.wildcard_blocks(name):
            return Lookup(reason='dynamic_receiver' if attrs else 'shadowed')
        if name in scope.imports:
            return self._external(call.scope, scope.imports[name], attrs)
        definitions = scope.children.get(name, ())
        if not definitions:
            return Lookup(reason='shadowed')
        if not attrs:
            return self._functions(call.scope, definitions)
        if len(attrs) == 1 and all(self.data.bodies[d].kind == 'class' for d in definitions):
            return self._members(call.scope, definitions, attrs[0], False)
        return Lookup(reason='dynamic_receiver')

    ## Emit exactly one site, even when no candidate is supported.
    ## 每处调用仅生成一条记录，无候选时也保留。
    #
    #  @param call Collected call.
    #  @return Public site without syntax references.
    def resolve(self, call: Pending) -> CallSite:
        result = self._lookup(call)
        creation = merge_targets(result.creation) if result.creation else ()
        ordinary = merge_targets(result.targets)
        targets = creation + ordinary
        reason = result.reason
        if not targets:
            status = 'unresolved'
        elif result.uncertain or len(creation) > 1 or len(ordinary) > 1:
            status = 'candidate'
            reason = reason if result.uncertain and reason else 'multiple_targets'
        else:
            status = 'resolved'
        return CallSite(call.scope.owner, call.span, targets, status, reason)
