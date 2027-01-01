## @package pcresolve.flow.proofs.callables._callable_instance_binding
#  Prove restricted bindings for callable instances.
#
#
#  Narrow snapshot bindings for direct module-level, data-only constructions.
#  为模块级直接构造的纯数据实例建立受限的快照绑定。



import ast
import copy
import hashlib
import heapq
import json
from dataclasses import asdict, dataclass
from operator import itemgetter

from pcresolve.facts.program_facts import FunctionSignature
from pcresolve.flow.proofs.protocols import syntax_facts


NODE_LIMIT = 1000000
STATE_LIMIT = 2000


## Hash the canonical mapping of source paths to snapshot hashes.
## 对源码路径到快照哈希的规范映射计算摘要。
#
#  @param hashes Source paths and their content hashes.
#  @return Hexadecimal SHA-256 digest of the serialized mapping.
def snapshot_digest(hashes):
    return hashlib.sha256(json.dumps(hashes, sort_keys=True).encode('utf-8')).hexdigest()


## Evaluate a supported finite literal or previously captured name.
## 求值受支持的有限字面量或先前记录的名称。
#
#  @param node Expression to evaluate without executing source code.
#  @param values Previously captured finite values by name.
#  @return Structured value, or None when the expression is unsupported.
def finite(node, values):
    if isinstance(node, ast.Constant) and type(node.value) in (
            str, int, float, bool, type(None)):
        return {'kind': 'literal', 'value': node.value}
    if isinstance(node, ast.Name):
        return copy.deepcopy(values.get(node.id))
    if isinstance(node, ast.Dict) and len(node.keys) <= STATE_LIMIT:
        items = {}
        for key, value in zip(node.keys, node.values):
            fact = finite(value, values)
            if (not isinstance(key, ast.Constant) or type(key.value) is not str
                    or fact is None):
                return None
            items[key.value] = fact
        return {'kind': 'mapping', 'items': items}
    if isinstance(node, (ast.Tuple, ast.List)) and len(node.elts) <= STATE_LIMIT:
        items = [finite(item, values) for item in node.elts]
        if all(item is not None for item in items):
            return {'kind': 'tuple' if isinstance(node, ast.Tuple) else 'list', 'items': items}
    return None


## References in traversal order, scoped to one complete source index.
## 按遍历顺序保存引用，生命周期限于一次成功建立的源码索引。
@dataclass(frozen=True)
class _References:
    records: dict
    truncated: bool
    limit: int


## Instance-specific permissions and decisions, never stored with reference records.
## 当前实例的许可和判断，不与引用记录一起缓存。
@dataclass(frozen=True)
class _Query:
    instance: str
    watched: set
    approved: set
    issue: object

    ## Apply the original use rules to one relevant reference.
    ## 对一条相关引用应用原有的使用规则。
    #
    #  @param record Ordered occurrence and parent context.
    #  @return None.
    def consider(self, record):
        _, key, owner, node, direct, nested = record
        if key in self.watched:
            if not (key == self.instance and direct):
                self.issue('callable_instance_visible_write_or_escape', owner, node)
        elif not nested:
            self.issue('callable_instance_module_alias_or_escape', owner, node)


## Collect possible names bound by literal positional and keyword packs.
## 收集位置及关键字字面量展开后可能绑定的名称。
#
#  @param call Top-level constructor candidate.
#  @return Potential argument expressions without resolving the call.
def _arguments(call):
    for arg in call.args:
        if isinstance(arg, ast.Starred) and isinstance(arg.value, (ast.Tuple, ast.List)):
            yield from arg.value.elts
        else:
            yield arg
    for kw in call.keywords:
        if kw.arg is None and isinstance(kw.value, ast.Dict):
            yield from kw.value.values
        else:
            yield kw.value


## Preselect a superset before visiting references that may precede their definitions.
## 在遍历可能早于定义出现的引用之前预收候选键超集。
#
#  @param analyzer Owner of the complete module index.
#  @return Qualified instance, argument and module keys.
def _candidate_keys(analyzer):
    keys = set()
    for module, bodies in analyzer.module_bodies.items():
        if len(bodies) != 1:
            continue
        for statement in bodies[0][1]:
            if not isinstance(statement, (ast.Assign, ast.AnnAssign)):
                continue
            if not isinstance(statement.value, ast.Call):
                continue
            targets = statement.targets if isinstance(statement, ast.Assign) else [statement.target]
            names = [target.id for target in targets if isinstance(target, ast.Name)]
            if names:
                keys.add(module)
                names.extend(arg.id for arg in _arguments(statement.value)
                             if isinstance(arg, ast.Name))
                keys.update(module + '.' + name for name in names)
    return keys


## Walk the original stack once, recording occurrences or checking a single query directly.
## 沿原栈顺序遍历一次，收集引用或直接检查单次查询。
#
#  @param analyzer Current analyzer with its optional cooperative budget.
#  @param module_ref Source identity supplying the owner type.
#  @param keys Record lists by candidate key, or the relevant keys for a direct query.
#  @param query Direct query, or None when collecting shared records.
#  @return Truncation flag, or None if collection must retry with permissions.
def _reference_scan(analyzer, module_ref, keys, query=None):
    ordinal = 0
    for module, bodies in analyzer.module_bodies.items():
        for path, body in bodies:
            owner = type(module_ref)(module, '', path)
            imports = analyzer.imports.get(module, {})
            for statement in body:
                pending = [(statement, None)]
                while pending:
                    node, parent = pending.pop()
                    ordinal += 1
                    if analyzer._analysis_budget is not None:
                        analyzer._analysis_budget.checkpoint()
                    if ordinal > NODE_LIMIT:
                        return True
                    pending.extend((child, node) for child in ast.iter_child_nodes(node))
                    if query is not None and id(node) in query.approved:
                        continue
                    if not isinstance(node, (ast.Name, ast.Attribute)):
                        continue
                    spelling = syntax_facts.binding_name(node)
                    if spelling is None:
                        if query is None:
                            return None
                        names = syntax_facts.uncertain_bindings(node, analyzer.module_bodies)
                        if any(k in keys for k in names):
                            query.issue('callable_instance_visible_write_or_escape', owner, node)
                        continue
                    first, dot, rest = spelling.partition('.')
                    key = imports.get(first, module + '.' + first) + dot + rest
                    if key in keys:
                        direct = isinstance(parent, ast.Call) and parent.func is node
                        nested = isinstance(parent, ast.Attribute)
                        item = (ordinal, key, owner, node, direct, nested)
                        if query is None:
                            keys[key].append(item)
                        else:
                            query.consider(item)
    return False


## Check one instance with original permissions, accounting and interruption order.
## 按原有许可、计量和中断顺序检查一个实例。
#
#  @param analyzer Current analyzer.
#  @param module_ref Source module identity.
#  @param keys All watched names and their owning modules.
#  @param query Current instance permissions and issue sink.
#  @return Whether the node limit interrupted the scan.
def _direct(analyzer, module_ref, keys, query):
    return _reference_scan(analyzer, module_ref, keys, query)


## Merge only the requested lists, retaining original visit order and node identity.
## 仅合并请求的记录列表，保留原访问顺序和节点身份。
#
#  @param table Complete records or a prefix with explicit truncation.
#  @param keys Requested names and modules.
#  @param query Current instance permissions and issue sink.
#  @return Whether the original walk was truncated.
def _project(table, keys, query):
    for record in heapq.merge(*(table.records[k] for k in keys), key=itemgetter(0)):
        if id(record[3]) not in query.approved:
            query.consider(record)
    return table.truncated


## Publish only a fully collected table from the same successful index.
## 仅在成功索引代次不变且收集正常结束时发布引用表。
#
#  @param analyzer Owner of the generation-local table.
#  @param module_ref Source module identity.
#  @param keys Required keys for this request.
#  @param query Per-instance checks, never retained.
#  @return Whether the scan reached the original fixed limit.
def _references(analyzer, module_ref, keys, query):
    if (analyzer._analysis_budget is not None or analyzer._indexed_snapshot is None
            or getattr(analyzer, '_instance_references_building', False)
            or len(analyzer.module_bodies.get(module_ref.module, ())) != 1):
        return _direct(analyzer, module_ref, keys, query)
    table = analyzer._instance_references
    if table is None or table.limit != NODE_LIMIT:
        generation = analyzer._indexed_snapshot
        analyzer._instance_references_building = True
        try:
            records = {key: [] for key in _candidate_keys(analyzer)}
            if keys <= records.keys():
                cut = _reference_scan(analyzer, module_ref, records)
                if (cut is not None and generation is analyzer._indexed_snapshot
                        and analyzer._analysis_budget is None):
                    table = _References(records, cut, NODE_LIMIT)
                    analyzer._instance_references = table
        finally:
            analyzer._instance_references_building = False
    if table is None or table.limit != NODE_LIMIT or not keys <= table.records.keys():
        return _direct(analyzer, module_ref, keys, query)
    return _project(table, keys, query)


## Explain a saved source candidate without promoting runtime dispatch.
## 解释保存的源码候选，不将其提升为已确认的运行时分派。
#
#  @param summary Current value-flow summary and its source snapshot.
#  @param facts Direct module constructor provenance.
#  @param target Exact source __call__ definition.
#  @return Conditional binding and closed finite initial state, or explicit issues.
def source_binding(summary, facts, target):
    analyzer = summary.analyzer
    key = facts['qualified_name'], target[0]
    cache = analyzer._callable_instance_binding_cache
    if key in cache:
        return copy.deepcopy(cache[key])
    ref, method = target
    module_ref = facts['module_ref']
    class_ref = facts['class_ref']
    issues, evidence, approved = [], [], set()
    values, state = {}, {}
    parameters = method.args.posonlyargs + method.args.args

    ## Record a distinct uncertainty, optionally with source evidence.
    ## 记录不重复的不确定性及可选的源码证据。
    #
    #  @param reason Boundary or uncertainty identifier.
    #  @param owner Definition containing the evidence, when known.
    #  @param node AST node providing evidence, when available.
    #  @return None.
    def issue(reason, owner=None, node=None):
        item = {'reason': reason}
        if node is not None:
            item['evidence'] = summary.evidence_at(owner or module_ref, node)
        if item not in issues:
            issues.append(item)

    ## Mark a supported statement and its nodes as accounted for.
    ## 将受支持的语句及其节点标记为已处理。
    #
    #  @param owner Definition containing the statement.
    #  @param statement Supported source statement.
    #  @return None.
    def permit(owner, statement):
        evidence.append(summary.evidence_at(owner, statement))
        approved.update(id(node) for node in ast.walk(statement))

    # Require an ordinary, uniquely resolved class and constructor before binding.
    # 绑定前要求类和构造函数可唯一解析，且不涉及自定义协议。
    matches = analyzer._definition_index.find(class_ref.module, class_ref.qualname, kind='class')
    cls = matches[0][1] if len(matches) == 1 else None
    if cls is None or cls.bases or cls.decorator_list or cls.keywords:
        issue('callable_instance_class_lookup_unconfirmed')
    methods = [member for member in cls.body if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef))] if cls else []
    initializers = [(r, n) for r, n in analyzer._definition_index.find(
        class_ref.module, class_ref.qualname + '.__init__') if isinstance(n, ast.FunctionDef)]
    init = initializers[0] if len(initializers) == 1 else None
    custom = {'__getattribute__', '__getattr__', '__setattr__', '__delattr__', '__new__', '__slots__'}
    if (not parameters or not isinstance(method, ast.FunctionDef) or method.decorator_list
            or any(member.name in custom or member.decorator_list for member in methods)):
        issue('callable_instance_protocol_unconfirmed')
    if init is None or init[1].decorator_list:
        issue('callable_instance_constructor_unconfirmed')

    # Reconstruct only bounded literal state preceding the construction.
    # 仅重建构造之前可确定且有界的字面量状态。
    argument_names = {record['node'].id for record in facts['arguments']
                      if isinstance(record.get('node'), ast.Name)}
    watched = {facts['qualified_name']} | {module_ref.module + '.' + name for name in argument_names}
    watched_modules = {name.rpartition('.')[0] for name in watched}
    for statement in facts['source_body']:
        if statement is facts['assignment']:
            permit(module_ref, statement)
            break
        targets = (statement.targets if isinstance(statement, ast.Assign) else
                   [statement.target] if isinstance(statement, ast.AnnAssign) else [])
        for destination in targets:
            root = destination
            while isinstance(root, (ast.Attribute, ast.Subscript)):
                root = root.value
            if not isinstance(root, ast.Name) or root.id not in argument_names:
                continue
            value = finite(statement.value, values)
            if isinstance(destination, ast.Name) and value is not None:
                values[destination.id] = value
                permit(module_ref, statement)
            elif (isinstance(destination, ast.Subscript) and isinstance(destination.value, ast.Name)
                    and isinstance(destination.slice, ast.Constant)
                    and type(destination.slice.value) is str and value is not None
                    and values.get(root.id, {}).get('kind') == 'mapping'):
                values[root.id]['items'][destination.slice.value] = value
                permit(module_ref, statement)
            else:
                issue('callable_instance_state_unconfirmed', node=statement)
    if init:
        init_ref, initializer = init
        args = initializer.args.posonlyargs + initializer.args.args
        defaults = dict(FunctionSignature.from_ast(initializer.args).defaults)
        constructor_values = {}
        for record in facts['arguments']:
            constructor_values[record['parameter']] = finite(record['node'], values)
        for name, default in defaults.items():
            if name not in constructor_values:
                constructor_values[name] = finite(default, {})
        if (not args or initializer.args.vararg or initializer.args.kwarg
                or any(value is None for value in constructor_values.values())):
            issue('callable_instance_state_unconfirmed')
        init_name = args[0].arg if args else ''
        for statement in initializer.body:
            if isinstance(statement, ast.Pass) or (isinstance(statement, ast.Expr)
                    and isinstance(statement.value, ast.Constant)
                    and type(statement.value.value) is str):
                continue
            destinations = statement.targets if isinstance(statement, ast.Assign) else []
            value = finite(statement.value, constructor_values) if destinations else None
            if (len(destinations) != 1 or not isinstance(destinations[0], ast.Attribute)
                    or not isinstance(destinations[0].value, ast.Name)
                    or destinations[0].value.id != init_name or value is None
                    or destinations[0].attr.startswith('__')):
                issue('callable_instance_constructor_effects_unmodeled', init_ref, statement)
                continue
            state[destinations[0].attr] = value
            evidence.append(summary.evidence_at(init_ref, statement))
        if cls:
            for member in cls.body:
                if not isinstance(member, (ast.FunctionDef, ast.Assign, ast.AnnAssign, ast.Pass)) and not (
                        isinstance(member, ast.Expr) and isinstance(member.value, ast.Constant)
                        and type(member.value.value) is str):
                    issue('callable_instance_class_effects_unmodeled', class_ref, member)
                if any(isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)
                       and node.id in custom for node in ast.walk(member)):
                    issue('callable_instance_protocol_unconfirmed', class_ref, member)
                if getattr(member, 'name', None) in state or (not isinstance(
                        member, (ast.FunctionDef, ast.AsyncFunctionDef)) and any(
                            isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store)
                            and node.id in state for node in ast.walk(member))):
                    issue('callable_instance_state_descriptor_unconfirmed', class_ref, member)
                if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef)) and member is not initializer:
                    receiver = (member.args.posonlyargs + member.args.args)
                    receiver = receiver[0].arg if receiver else ''
                    for node in ast.walk(member):
                        if isinstance(node, (ast.Attribute, ast.Subscript)):
                            root = node
                            while isinstance(root, (ast.Attribute, ast.Subscript)):
                                root = root.value
                            if isinstance(root, ast.Name) and root.id == receiver and isinstance(
                                    node.ctx, (ast.Store, ast.Del)):
                                issue('callable_instance_state_write', class_ref, node)
                        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                            root = node.func.value
                            while isinstance(root, (ast.Attribute, ast.Subscript)):
                                root = root.value
                            if isinstance(root, ast.Name) and root.id == receiver:
                                issue('callable_instance_state_protocol_unmodeled', class_ref, node)
                    for node in ast.walk(member):
                        for child in ast.iter_child_nodes(node):
                            if (isinstance(child, ast.Name) and child.id == receiver
                                    and isinstance(child.ctx, ast.Load) and not isinstance(node, ast.Attribute)):
                                issue('callable_instance_receiver_escape', class_ref, node)

    # Any unmodeled write or escape invalidates the proposed static binding.
    # 任何未建模的写入或逃逸都会使拟议的静态绑定失去确认依据。
    writes, truncated = analyzer._class_binding_writes(include_escapes=True)
    if truncated:
        issue('callable_instance_binding_budget')
    for written, attribute, reason, owner, node in writes:
        if written == class_ref and attribute in {'__call__', '__init__', '*', '__bases__', '__class__'} | custom | set(state):
            issue(reason, owner, node)

    query = _Query(facts['qualified_name'], watched, approved, issue)
    if _references(analyzer, module_ref, watched | watched_modules, query):
        issue('callable_instance_binding_budget')
    evidence.extend([summary.evidence_at(class_ref, cls)] if cls else [])
    evidence.append(summary.evidence_at(ref, method))
    if len(approved) + (sum(1 for _ in ast.walk(init[1])) if init else 0) > STATE_LIMIT:
        issue('callable_instance_state_budget')
    result = {'status': 'unconfirmed' if issues else 'source_bound',
              'basis': 'source_snapshot', 'runtime_target_confirmed': False,
              'target': asdict(ref), 'instance_type': asdict(class_ref),
              'definition': summary.evidence_at(ref, method),
              'implicit_binding': {'parameter': parameters[0].arg if parameters else None,
                                   'status': 'unconfirmed' if issues else 'static_bound'},
              'receiver_state': state if not issues else {}, 'issues': issues,
              'evidence': evidence, 'source_hashes': {path: analyzer.hashes[path] for path in
                  {ref.file_path, class_ref.file_path, module_ref.file_path} if path in analyzer.hashes},
              'source_hash_policy': 'utf-8-sig-universal-newlines',
              'snapshot_sha256': snapshot_digest(analyzer.hashes),
              'assumptions': ['source_snapshot_bindings_hold', 'standard_instance_construction_and_lookup',
                              'no_external_monkeypatch_or_import_hook',
                              'no_unmodeled_indirect_instance_or_state_mutation']}
    cache[key] = copy.deepcopy(result)
    return result
