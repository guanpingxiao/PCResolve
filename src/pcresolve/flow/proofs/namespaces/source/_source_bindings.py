## @package pcresolve.flow.proofs.namespaces.source._source_bindings
#  Trace conditional source bindings.
#
#
#  Conditional declaration references, separate from callable/body preservation.
#  本模块在有界模块绑定路径中追踪条件式声明引用，不证明调用对象或函数体绑定。



import ast
import copy
import operator

from pcresolve.flow.proofs.namespaces.modules._export_lists import ExportListResolver, _OpenExports, implicit_submodule
from pcresolve.facts.import_facts import import_facts, resolve_relative_module
from pcresolve.facts.scope_facts import statement_scope_facts
from pcresolve.frontend.source_snapshot import FLOW_SOURCE


## Select a source function declaration along bounded module-binding paths.
#  No target module is imported. Decorators and execution fields need other proofs.
## 通过有界模块绑定路径选择源码函数声明；不会导入目标模块。
class SourceBindingResolver(ExportListResolver):
    ## Configure an optional target interpreter version for source conditions.
    ## 配置用于源码条件判断的可选目标解释器版本。
    #
    #  @param import_roots Source import roots.
    #  @param target_python_version Target interpreter version, or None when unknown.
    #  @param args Existing positional source binding limits.
    #  @param options Existing keyword source binding limits.
    #  @return None.
    def __init__(self, import_roots, *args, target_python_version=None, **options):
        super().__init__(import_roots, *args, **options)
        if (target_python_version is not None
                and (not isinstance(target_python_version, tuple)
                     or len(target_python_version) != 3
                     or any(type(part) is not int or part < 0 for part in target_python_version))):
            raise ValueError('Target Python version must be a three-integer tuple')
        self.target_python_version = target_python_version

    ## Determine version branches for direct sys imports under source-binding assumptions.
    ## 在源码绑定假设下，使用 sys 直接导入判断版本分支。
    #
    #  @param document Source module snapshot.
    #  @return Mapping of if nodes to their determined truth values.
    def _version_branches(self, document):
        if self.target_python_version is None:
            return {}
        tree = document.tree
        nodes = list(ast.walk(tree))
        imports = {item.asname or 'sys': node.lineno for node in tree.body
                   if isinstance(node, ast.Import) for item in node.names if item.name == 'sys'}
        aliases = set(imports)
        parents = {child: node for node in nodes for child in ast.iter_child_nodes(node)}
        for node in nodes:
            if isinstance(node, ast.Name) and isinstance(node.ctx, (ast.Store, ast.Del)):
                aliases.discard(node.id)
            if isinstance(node, ast.ExceptHandler) and node.name:
                aliases.discard(node.name)
            if isinstance(node, (getattr(ast, 'MatchAs', ()), getattr(ast, 'MatchStar', ()))):
                if node.name:
                    aliases.discard(node.name)
            if isinstance(node, getattr(ast, 'MatchMapping', ())) and node.rest:
                aliases.discard(node.rest)
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                aliases.discard(node.name)
            if isinstance(node, ast.arg):
                aliases.discard(node.arg)
            if (isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load)
                    and not (isinstance(parents.get(node), ast.Attribute)
                             and parents[node].value is node)):
                aliases.discard(node.id)
            if (isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name)
                    and isinstance(node.ctx, (ast.Store, ast.Del))):
                aliases.discard(node.value.id)
            if isinstance(node, ast.Call):
                for argument in (*node.args, *(item.value for item in node.keywords)):
                    if isinstance(argument, ast.Name):
                        aliases.discard(argument.id)
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                for item in node.names:
                    if not (isinstance(node, ast.Import) and item.name == 'sys'):
                        aliases.discard(item.asname or item.name.split('.')[0])
        comparisons = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
                       ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge}
        branches = {}
        for node in nodes:
            if not isinstance(node, ast.If) or not isinstance(node.test, ast.Compare):
                continue
            test = node.test
            if len(test.ops) != 1 or len(test.comparators) != 1:
                continue
            value = test.left
            if not (isinstance(value, ast.Subscript) and isinstance(value.slice, ast.Slice)
                    and value.slice.lower is None and value.slice.step is None
                    and isinstance(value.slice.upper, ast.Constant)
                    and type(value.slice.upper.value) is int
                    and 0 <= value.slice.upper.value <= 3):
                continue
            attr = value.value
            if not (isinstance(attr, ast.Attribute) and attr.attr == 'version_info'
                    and isinstance(attr.value, ast.Name) and attr.value.id in aliases
                    and imports[attr.value.id] < node.lineno):
                continue
            target = test.comparators[0]
            if not (isinstance(target, ast.Tuple) and all(
                    isinstance(item, ast.Constant) and type(item.value) is int
                    for item in target.elts)):
                continue
            compare = comparisons.get(type(test.ops[0]))
            if compare is not None:
                branches[node] = compare(self.target_python_version[:value.slice.upper.value],
                                         tuple(item.value for item in target.elts))
        return branches

    ## Capture syntax locations and declaration guards for source binding proofs.
    ## 收集源码绑定证明所需的位置与声明防护信息。
    #
    #  @param self Resolver instance holding immutable source documents.
    #  @param module Module name whose source snapshot is being inspected.
    #  @param node AST node whose source span is requested.
    #  @return Mapping containing the file path and AST source coordinates.
    def _span(self, module, node):
        return {'file_path': self.documents[module].file_path,
                **{field: getattr(node, field) for field in
                   ('lineno', 'col_offset', 'end_lineno', 'end_col_offset')}}

    ## Reject namespace operations that can invalidate a static binding proof.
    ## 拒绝可能使静态绑定证明失效的命名空间操作。
    #
    #  @param self Resolver instance holding source and analysis budgets.
    #  @param module Module name whose namespace is guarded.
    #  @param name Attribute whose source binding is being resolved.
    #  @return None when the module uses only supported namespace operations.
    def _guard(self, module, name):
        document = self.source(module)
        parents, aliases = {}, {}
        for node in ast.walk(document.tree):
            self.charge()
            for child in ast.iter_child_nodes(node):
                parents[child] = node
            for fact in import_facts(node):
                if fact.kind == 'import':
                    qualified = fact.name if fact.asname else fact.python_binding
                elif not fact.wildcard:
                    base = resolve_relative_module(module, document.file_path.endswith('__init__.py'),
                                                   fact.module, fact.level)
                    qualified = base + '.' + fact.name
                else:
                    child = implicit_submodule(module, document.file_path.endswith('__init__.py'), fact)
                    if child is not None:
                        aliases.setdefault(child.rpartition('.')[2], set()).add(child)
                    continue
                aliases.setdefault(fact.python_binding, set()).add(qualified)

        ## Prove a bounded literal globals() write cannot touch the requested name.
        ## 仅当有限字面量 globals() 写入不会触及目标名称时才予以忽略。
        #
        #  @param node Loaded AST name used as the globals() callee.
        #  @return True only for a finite, statically disjoint key set.
        def finite_global_write(node):
            if ('globals' in statement_scope_facts(document.tree.body).bound
                    or not isinstance(node, ast.Name) or not isinstance(node.ctx, ast.Load)):
                return False
            call = parents.get(node)
            target = parents.get(call)
            assignment = parents.get(target)
            if (not isinstance(call, ast.Call) or call.func is not node or call.args or call.keywords
                    or not isinstance(target, ast.Subscript) or target.value is not call
                    or not isinstance(target.ctx, ast.Store)
                    or not isinstance(assignment, (ast.Assign, ast.AnnAssign))
                    or isinstance(assignment, ast.Assign)
                    and (len(assignment.targets) != 1 or assignment.targets[0] is not target)
                    or isinstance(assignment, ast.AnnAssign) and assignment.target is not target):
                return False
            # A matching key would invalidate the binding proof immediately.
            # 若键集合可能包含目标名称，绑定证明立即失效。
            key = target.slice
            if not isinstance(key, ast.Name):
                return False
            current = assignment
            loop = None
            while current in parents:
                current = parents[current]
                if isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                    return False
                if isinstance(current, (ast.For, ast.AsyncFor)):
                    loop = current
                    break
            if (loop is None or not isinstance(loop.target, ast.Name)
                    or loop.target.id != key.id or not isinstance(loop.iter, (ast.List, ast.Tuple))
                    or not loop.iter.elts or len(loop.iter.elts) > 64
                    or any(not isinstance(item, ast.Constant) or type(item.value) is not str
                           for item in loop.iter.elts)):
                return False
            keys = {item.value for item in loop.iter.elts}
            if name in keys:
                return False
            # The loop target is the only permitted write to the key variable;
            # otherwise the finite literal set would not bound the subscript.
            for statement in loop.body:
                for candidate in ast.walk(statement):
                    if (isinstance(candidate, ast.Name) and candidate.id == key.id
                            and isinstance(candidate.ctx, (ast.Store, ast.Del))):
                        return False
            return True

        ## Resolve an imported name or attribute to its canonical dotted path.
        ## 将导入名称或属性解析为规范化点分路径。
        #
        #  @param node Loaded AST name or attribute expression.
        #  @return Set of canonical paths supported by import aliases.
        def canonical(node):
            parts = []
            while isinstance(node, ast.Attribute):
                parts.append(node.attr)
                node = node.value
            return ({'.'.join([head, *reversed(parts)])
                     for head in aliases.get(node.id, ())}
                    if isinstance(node, ast.Name) else set())

        ## Recognize supported function shapes whose body is deferred during module initialization.
        ## 识别模块初始化期间函数体延迟执行的受支持结构。
        #
        #  @param node Dynamic operation inside a function body.
        #  @return True for an unreferenced top-level function or a deferred factory result.
        def deferred_nested_operation(node):
            enclosing = []
            current = node
            while current in parents:
                current = parents[current]
                if isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
                    enclosing.append(current)
            if len(enclosing) == 1 and isinstance(enclosing[0], ast.FunctionDef):
                function = enclosing[0]
                current = node
                while current in parents and parents[current] is not function:
                    current = parents[current]
                return (parents.get(function) is document.tree and current in function.body
                        and not function.decorator_list
                        and not any(isinstance(other, ast.Name) and other.id == function.name
                                    for other in ast.walk(document.tree)))
            if (len(enclosing) != 2 or not all(isinstance(item, ast.FunctionDef)
                                                for item in enclosing)):
                return False
            inner, outer = enclosing
            current = node
            while current in parents and parents[current] is not inner:
                current = parents[current]
            if (parents.get(outer) is not document.tree or inner not in outer.body
                    or current not in inner.body or outer.decorator_list or inner.decorator_list):
                return False
            for candidate in ast.walk(outer):
                if isinstance(candidate, ast.Name) and candidate.id == inner.name:
                    if not (isinstance(candidate.ctx, ast.Load)
                            and isinstance(parents.get(candidate), ast.Return)):
                        return False
            for candidate in ast.walk(document.tree):
                if not (isinstance(candidate, ast.Name) and candidate.id == outer.name):
                    continue
                call = parents.get(candidate)
                if (isinstance(candidate.ctx, ast.Load) and isinstance(call, ast.Call)
                        and call.func is candidate and isinstance(parents.get(call), ast.Expr)
                        and parents.get(parents[call]) is document.tree):
                    continue
                current = candidate
                child = None
                while current in parents and parents[current] is not document.tree:
                    child, current = current, parents[current]
                if not (isinstance(current, (ast.FunctionDef, ast.AsyncFunctionDef))
                        and not current.decorator_list and child in current.body
                        and not any(isinstance(other, ast.Name) and other.id == current.name
                                    for other in ast.walk(document.tree))):
                    return False
            return True

        branches = self._version_branches(document)
        excluded = set()
        for statement, truth in branches.items():
            for child in statement.orelse if truth else statement.body:
                excluded.update(ast.walk(child))

        # Scan syntax except proven-dead version branches; reflection can escape bindings.
        # 检查确定不可达版本分支之外的语法，防止反射式访问绕过绑定分析。
        for node in ast.walk(document.tree):
            if node in excluded:
                continue
            self.charge()
            if isinstance(node, ast.Global) and {name, '__getattr__'} & set(node.names):
                raise _OpenExports('source_binding_runtime_global_write', module, node)
            if (isinstance(node, ast.NamedExpr) and isinstance(node.target, ast.Name)
                    and node.target.id in (name, '__getattr__')):
                raise _OpenExports('source_binding_expression_rebinding', module, node)
            if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
                imported = canonical(node)
                if imported & {'sys.modules', 'sys.meta_path', 'sys.path_hooks',
                               'importlib.import_module',
                               'builtins.globals', 'builtins.locals', 'builtins.vars',
                               'builtins.exec', 'builtins.eval', 'builtins.__import__'}:
                    raise _OpenExports('source_binding_namespace_capability', module, node)
                if node.id in ('exec', 'eval', 'locals', 'vars', '__import__', '__builtins__'):
                    if node.id == 'exec' and deferred_nested_operation(node):
                        continue
                    raise _OpenExports('source_binding_dynamic_namespace', module, node)
                if node.id == 'globals':
                    call = parents.get(node)
                    attribute = parents.get(call)
                    use = parents.get(attribute)
                    if not (isinstance(call, ast.Call) and call.func is node
                            and not call.args and not call.keywords
                            and isinstance(attribute, ast.Attribute) and attribute.value is call
                            and attribute.attr in ('keys', 'values', 'items')
                            and isinstance(use, ast.Call) and use.func is attribute
                            and not use.args and not use.keywords):
                        if not finite_global_write(node):
                            raise _OpenExports('source_binding_namespace_escape', module, node)
            if isinstance(node, (ast.Name, ast.Attribute)) and isinstance(node.ctx, ast.Load):
                parent = parents.get(node)
                if module in canonical(node) and not (
                        isinstance(parent, ast.Attribute) and parent.value is node):
                    raise _OpenExports('source_binding_own_module_escape', module, node)
            if isinstance(node, ast.Attribute):
                if node.attr in ('__dict__', '__globals__', '__import__', 'import_module',
                                 'meta_path', 'path_hooks'):
                    raise _OpenExports('source_binding_reflective_namespace', module, node)
                if (node.attr == 'modules' and isinstance(node.value, ast.Name)
                        and 'sys' in aliases.get(node.value.id, ())):
                    raise _OpenExports('source_binding_module_registry', module, node)
                if isinstance(node.ctx, (ast.Store, ast.Del)) and (
                        node.attr == '__class__' or module in canonical(node.value)):
                    raise _OpenExports('source_binding_module_layout_or_attribute', module, node)
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == 'getattr' and len(node.args) >= 2
                    and 'sys' in canonical(node.args[0])):
                raise _OpenExports('source_binding_module_registry', module, node)

    ## Resolve and cache the export list while preserving snapshot consistency.
    ## 解析并缓存导出列表，同时保持源码快照一致性。
    #
    #  @param self Resolver instance sharing module and node budgets.
    #  @param module Imported module whose declared exports are requested.
    #  @return Export facts, or None when a complete export proof is unavailable.
    def _exports(self, module):
        if module in self.export_cache:
            return self.export_cache[module]
        available = max(1, self.remaining)
        reader = ExportListResolver(self.roots, max_nodes=available,
            max_modules=self.max_modules, max_depth=self.max_depth,
            max_names=self.max_names, budget=self.budget)
        fact = reader.resolve(module, validate_module_inputs=True)
        self.remaining -= available - reader.remaining
        if self.remaining < 0:
            raise _OpenExports('export_list_budget', module)
        if reader.last_boundary in ('export_list_budget', 'export_module_budget'):
            raise _OpenExports(reader.last_boundary, module)
        # A failed list proof is an unknown star, not proof of no binding.
        # 导出列表证明失败意味着星号导入未知，不能据此断言名称不存在。
        if fact is not None:
            for key, document in reader.documents.items():
                if key in self.documents and self.documents[key].sha256 != document.sha256:
                    raise _OpenExports('source_binding_snapshot_changed', key)
                if key not in self.documents:
                    if len(self.documents) >= self.max_modules:
                        raise _OpenExports('export_module_budget')
                    self.documents[key] = document
            self.export_facts.append(fact)
        self.export_cache[module] = fact
        return fact

    ## Detect statements that may bind the target or dynamic module fallback.
    ## 检测可能绑定目标名称或动态模块回退函数的语句。
    #
    #  @param self Resolver instance used to inspect import syntax.
    #  @param statement Module-level statement to inspect.
    #  @param name Target module attribute name.
    #  @return True when the statement may change the tracked binding.
    def _touches(self, statement, name):
        if {name, '__getattr__'} & statement_scope_facts([statement]).bound:
            return True
        return any(isinstance(node, ast.ImportFrom) and any(
            fact.wildcard for fact in import_facts(node)) for node in ast.walk(statement))

    ## Select declarations through bounded imports and conditional module paths.
    ## 沿有界导入和条件模块路径选择声明。
    #
    #  @param self Resolver instance carrying path state and analysis limits.
    #  @param module Source module being traversed.
    #  @param name Module attribute whose declaration is selected.
    #  @return Binding states with conditions, imports, and fallback status.
    def _select(self, module, name):
        key = (module, name)
        if key in self.selected:
            return copy.deepcopy(self.selected[key])
        if key in self.selecting or len(self.selecting) >= self.max_depth:
            raise _OpenExports('source_binding_cycle_or_depth', module)
        self.selecting.add(key)
        document = self.source(module)
        self._guard(module, name)

        ## Expand an imported declaration across each current lookup state.
        ## 将导入声明扩展到当前每条查找状态。
        #
        #  @param states Current bounded binding states.
        #  @param statement Import statement providing the evidence location.
        #  @param base Resolved imported module name.
        #  @param imported_name Imported attribute name.
        #  @param wildcard Whether the import is a star import.
        #  @return New states with child conditions and import evidence.
        def imported(states, statement, base, imported_name, wildcard):
            try:
                children = self._select(base, imported_name)
            except _OpenExports as error:
                if str(error) in ('export_list_budget', 'export_module_budget',
                                  'source_binding_snapshot_changed'):
                    raise
                children = [{'value': False, 'fallback': True, 'conditions': [], 'imports': []}]
            result = []
            for state in states:
                for child in children:
                    if child['value'] is None and not child['fallback'] and wildcard:
                        # __all__ demands the missing attribute; this import
                        # cannot complete normally on that source path.
                        continue
                    result.append({**state,
                        'value': child['value'] if child['value'] is not None else False,
                        'conditions': state['conditions'] + child['conditions'],
                        'imports': state['imports'] + child['imports'] + [{
                            'module': module, 'imported_module': base,
                            'binding_name': name,
                            'imported_name': imported_name, 'wildcard': wildcard,
                            'completion': 'normal_import_return_only',
                            'evidence': self._span(module, statement)}]})
            return result

        ## Evaluate module statements in order while keeping branch evidence.
        ## 按顺序计算模块语句，并保留分支证据。
        #
        #  @param body Ordered module or branch statements to evaluate.
        #  @param states Incoming binding states.
        #  @return States remaining after normal completion of the statements.
        def evaluate(body, states):
            for statement in body:
                self.charge()
                if not states:
                    break
                if isinstance(statement, ast.Raise):
                    return []
                if isinstance(statement, ast.If) and self._touches(statement, name):
                    # Keep both branches when the version condition is not determined.
                    # 版本条件无法确定时保留两个分支。
                    branches = []
                    truth = version_branches.get(statement)
                    suites = (('if', statement.body), ('else', statement.orelse))
                    if truth is not None:
                        suites = (suites[0] if truth else suites[1],)
                    for label, suite in suites:
                        conditioned = [{**state, 'conditions': state['conditions'] + [{
                            'branch': label, 'evidence': self._span(module, statement.test)}]}
                            for state in states]
                        branches.extend(evaluate(suite, conditioned))
                    states = branches
                elif isinstance(statement, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    if statement.name == name:
                        value = (module, name, document.file_path, statement.lineno)
                        states = [{**state, 'value': value} for state in states]
                    if statement.name == '__getattr__':
                        states = [{**state, 'fallback': True} for state in states]
                elif isinstance(statement, (ast.Import, ast.ImportFrom)):
                    for fact in import_facts(statement):
                        if fact.kind == 'import':
                            if fact.python_binding == name:
                                states = [{**state, 'value': False} for state in states]
                            if fact.python_binding == '__getattr__':
                                states = [{**state, 'fallback': True} for state in states]
                            continue
                        base = resolve_relative_module(module,
                            document.file_path.endswith('__init__.py'), fact.module, fact.level)
                        if fact.wildcard:
                            exports = self._exports(base)
                            if exports is None:
                                states = [{**state, 'value': False, 'fallback': True}
                                          for state in states]
                                continue
                            if '__getattr__' in exports['values']:
                                states = [{**state, 'fallback': True} for state in states]
                            if name not in exports['values']:
                                continue
                        elif fact.python_binding != name:
                            if fact.python_binding == '__getattr__':
                                states = [{**state, 'fallback': True} for state in states]
                            continue
                        states = imported(states, statement, base,
                                          name if fact.wildcard else fact.name, fact.wildcard)
                elif isinstance(statement, ast.Delete):
                    deleted = {node.id for node in statement.targets if isinstance(node, ast.Name)}
                    states = [{**state, 'value': None if name in deleted else state['value'],
                               'fallback': False if '__getattr__' in deleted else state['fallback']}
                              for state in states]
                elif self._touches(statement, name):
                    bound = statement_scope_facts([statement]).bound
                    # Loops, handlers, pattern binding and arbitrary assignments
                    # cannot inherit a source declaration from their input.
                    # 循环、异常处理、模式绑定和任意赋值不能沿用输入中的源码声明。
                    states = [{**state, 'value': False,
                               'fallback': state['fallback'] or '__getattr__' in bound}
                              for state in states]
                # Bound path growth so nested conditionals cannot exhaust analysis.
                # 限制路径数量，避免嵌套条件耗尽分析预算。
                if len(states) > 64:
                    raise _OpenExports('source_binding_path_budget', module, statement)
            return states

        version_branches = self._version_branches(document)
        result = evaluate(document.tree.body,
                          [{'value': None, 'fallback': False, 'conditions': [], 'imports': []}])
        self.selecting.remove(key)
        self.selected[key] = copy.deepcopy(result)
        return result

    ## Capture a unique declaration selected on all successful bounded lookups.
    ## 在所有成功且有界的查找路径上捕获唯一声明。
    #
    #  @param module Explicit source module name under the configured import roots.
    #  @param name Single module attribute to trace, not a dotted runtime expression.
    #  @return Source reference or None; callable identity/body preservation are unproved.
    def resolve(self, module, name):
        self.remaining = self.max_nodes
        self.documents, self.selected, self.selecting = {}, {}, set()
        self.export_cache, self.export_facts = {}, []
        self.last_boundary = self.last_evidence = None
        try:
            if not isinstance(name, str) or not name.isidentifier():
                raise _OpenExports('invalid_source_binding_name', module)
            states = self._select(module, name)
            if any(state['value'] is False or state['value'] is None and state['fallback']
                   for state in states):
                raise _OpenExports('source_binding_open_lookup_path', module)
            values = {state['value'] for state in states if state['value'] is not None}
            if len(values) != 1:
                raise _OpenExports('source_binding_missing_or_competing_declaration', module)
            target_module, target_name, path, lineno = next(iter(values))
            hashes = {document.file_path: document.sha256 for document in self.documents.values()}
            captured = self.store.snapshot(hashes, FLOW_SOURCE, self.budget)
            if any(captured.documents[path].sha256 != digest for path, digest in hashes.items()):
                raise _OpenExports('source_binding_snapshot_changed', module)
        except _OpenExports as error:
            self.last_boundary, self.last_evidence = str(error), error.details
            return None
        paths = [{key: value for key, value in state.items() if key != 'value'}
                 for state in states if state['value'] is not None]
        unbound_paths = [{key: value for key, value in state.items() if key != 'value'}
                         for state in states if state['value'] is None]
        assumptions = {'source_snapshot_bindings_hold', 'standard_source_import_protocol',
            'standard_module_attribute_lookup', 'no_external_monkeypatch_or_import_hook',
            'no_unmodeled_indirect_module_mutation'}
        for fact in self.export_facts:
            assumptions.update(fact['assumptions'])
        return {'kind': 'source_module_binding_reference',
            'status': 'unique_declaration_when_lookup_succeeds',
            'basis': 'source_snapshot', 'requested': {'module': module, 'name': name},
            'target': {'module': target_module, 'qualname': target_name,
                       'file_path': path, 'lineno': lineno},
            'completion': 'normal_module_return_and_attribute_lookup_only',
            'may_be_unbound': any(state['value'] is None for state in states),
            'runtime_target_confirmed': False, 'callable_identity_proven': False,
            'body_binding_proven': False, 'paths': paths, 'unbound_paths': unbound_paths,
            'export_constructions': copy.deepcopy(self.export_facts),
            'source_hashes': hashes,
            'assumptions': sorted(assumptions)}
