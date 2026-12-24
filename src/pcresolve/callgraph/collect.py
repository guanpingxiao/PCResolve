## @package pcresolve.callgraph.collect
#  Collect lexical bindings and explicit calls.
#
#
#  Visit named bodies once and defer target lookup until all modules are indexed.
#  每个具名函数体只收集一次，全部模块建好索引后再查找目标。



import ast
from dataclasses import dataclass, field
from typing import Optional

from pcresolve.facts.call_resolution import DefinitionRecord
from pcresolve.facts.import_facts import import_facts, resolve_relative_module
from pcresolve.facts.program_facts import SourceSpan
from pcresolve.facts.scope_facts import ScopeFactPolicy, function_scope_facts

from .model import Definition, Diagnostic


_FUNCTIONS = (ast.FunctionDef, ast.AsyncFunctionDef)
_COMPREHENSIONS = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
_SCOPE = ScopeFactPolicy(True, False, False, True, False, False)


## Lexical names belonging to one concrete body, even for repeated qualified names.
## 单个具体作用域的名称，区分限定名相同的不同定义体。
@dataclass(eq=False)
class Scope:
    module: str
    owner: Optional[Definition] = None
    parent: Optional['Scope'] = None
    kind: str = 'module'
    bound: set = field(default_factory=set)
    blocked: set = field(default_factory=set)
    imports: dict = field(default_factory=dict)
    children: dict = field(default_factory=dict)
    last_star: int = 0
    direct: dict = field(default_factory=dict)
    writes: set = field(default_factory=set)
    receiver: str = ''
    descriptor: str = 'none'
    implicit_new: bool = False
    bases: tuple = ()
    class_keywords: bool = False
    instances: dict = field(default_factory=dict)

    ## Only an unconditional later binding can supersede a wildcard import.
    ## 只有后续无条件绑定才能覆盖通配导入带来的不确定性。
    #
    #  @param name Local symbol.
    #  @return Whether an unknown import could override this symbol.
    def wildcard_blocks(self, name):
        return bool(self.last_star and self.direct.get(name, 0) <= self.last_star)

    ## Bind an explicit import unless the same name has conflicting evidence.
    ## 记录显式导入，同名证据冲突时阻断解析。
    #
    #  @param node Import statement.
    #  @param package Whether the current file initializes a package.
    #  @return None
    def add_import(self, node, package):
        for fact in import_facts(node):
            name = fact.python_binding
            if fact.wildcard:
                self.last_star = max(self.last_star, node.lineno)
                continue
            if fact.kind == 'import':
                target = fact.name if fact.asname else name
            else:
                base = resolve_relative_module(self.module, package, fact.module, fact.level)
                target = '.'.join(filter(None, (base, fact.name)))
                if fact.level > self.module.count('.') + int(package):
                    self.blocked.add(name)
            if self.imports.setdefault(name, target) != target or name in self.children:
                self.blocked.add(name)


## Keep only the callable expression until resolution.
## 只在解析完成前保留被调用表达式。
@dataclass
class Pending:
    scope: Scope
    span: SourceSpan
    func: ast.expr
    hidden: frozenset
    position: tuple


## Track a statement's list identity and ordinal, including separate branch suites.
## 记录语句列表身份及序号，各分支分别编号。
#
#  @param node Statement or compound-statement helper.
#  @param position Enclosing statement position for expressions.
#  @return Child nodes with their nearest statement positions.
def _children(node, position):
    if isinstance(node, ast.AnnAssign):
        for child in (node.target, node.value):
            if child:
                yield child, position
    elif isinstance(node, (ast.stmt, ast.ExceptHandler)) or type(node).__name__ == 'match_case':
        for _, value in ast.iter_fields(node):
            if isinstance(value, list):
                for index, child in enumerate(value):
                    if isinstance(child, ast.AST):
                        yield child, (id(value), index) if isinstance(child, ast.stmt) else position
            elif isinstance(value, ast.AST):
                yield value, position
    else:
        for child in ast.iter_child_nodes(node):
            yield child, position


## Retain only a single local name assigned directly from a call.
## 仅记录直接接收调用结果的单个局部名称。
#
#  @param scope Current function.
#  @param node Assignment statement.
#  @param position Statement list and ordinal.
#  @return None
def _assignment(scope, node, position):
    if not isinstance(node.value, ast.Call):
        return
    if isinstance(node, ast.Assign):
        if len(node.targets) != 1:
            return
        target = node.targets[0]
    else:
        target = node.target
    if isinstance(target, ast.Name) and target.id not in scope.blocked:
        scope.instances[target.id] = (position, node.value.func)


## Identify standard descriptors and the first positional receiver.
## 识别标准描述符和首个位置形参接收者。
#
#  @param node Function syntax.
#  @param scope Function scope.
#  @return None
def _parameters(node, scope):
    facts = function_scope_facts(node, _SCOPE)
    scope.bound.update(facts.bound)
    scope.blocked.update(facts.globals | facts.nonlocals)
    args = node.args
    positional = args.posonlyargs + args.args
    scope.blocked.update(arg.arg for arg in positional + args.kwonlyargs)
    scope.blocked.update(arg.arg for arg in (args.vararg, args.kwarg) if arg)

    if scope.parent.kind != 'class':
        return
    decorators = node.decorator_list
    # Class creation gives these methods special binding even without decorators.
    # 创建类时这些方法即使没有装饰器也有特殊的绑定规则。
    scope.descriptor = {
        '__new__': 'none',
        '__init_subclass__': 'class',
        '__class_getitem__': 'class',
    }.get(node.name, 'instance')
    if decorators:
        scope.descriptor = 'unknown'
        if len(decorators) == 1 and isinstance(decorators[0], ast.Name):
            scope.descriptor = {
                'staticmethod': 'none',
                'classmethod': 'class',
                'property': 'property',
            }.get(decorators[0].id, 'unknown')
    # An undecorated allocator has a class argument for super(), even on explicit calls.
    # 无装饰器的分配方法有可供 super() 使用的类形参，显式调用仍不隐式绑定。
    scope.implicit_new = node.name == '__new__' and not decorators
    if positional and (scope.implicit_new or scope.descriptor in ('class', 'instance')):
        scope.receiver = positional[0].arg


## Schedule comprehension expressions with their own target masks.
## 按推导式各子表达式可见的局部变量安排遍历。
#
#  @param node Comprehension syntax.
#  @param hidden Existing target mask.
#  @return Expression and mask pairs.
def _comprehension(node, hidden):
    for generator in node.generators:
        yield generator.iter, hidden
        hidden = hidden.union(n.id for n in ast.walk(generator.target)
                              if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store))
        for expr in generator.ifs:
            yield expr, hidden
    if isinstance(node, ast.DictComp):
        yield node.key, hidden
        yield node.value, hidden
    else:
        yield node.elt, hidden


## Temporary records shared by the collection and resolution passes.
## 收集与解析两阶段共享的临时记录。
@dataclass
class Collection:
    records: list = field(default_factory=list)
    bodies: dict = field(default_factory=dict)
    modules: dict = field(default_factory=dict)
    calls: list = field(default_factory=list)
    diagnostics: list = field(default_factory=list)

    ## Index a concrete function or class under its immediate parent.
    ## 在直接父作用域下索引具体函数或类。
    #
    #  @param parent Enclosing scope.
    #  @param node Named definition.
    #  @param span Source location.
    #  @return New lexical scope.
    def _define(self, parent, node, span):
        name = node.name
        qualname = parent.owner.qualname + '.' + name if parent.owner else name
        owner = Definition(parent.module, qualname, span)
        kind = 'class' if isinstance(node, ast.ClassDef) else 'function'
        body = Scope(parent.module, owner, parent, kind)
        if kind == 'function':
            _parameters(node, body)
        else:
            body.bases = tuple(node.bases)
            body.class_keywords = bool(node.keywords)
        if name in parent.imports or name == parent.receiver:
            parent.blocked.add(name)
            if name == parent.receiver:
                parent.receiver = ''
        parent.children.setdefault(name, []).append(owner)
        self.bodies[owner] = body
        self.records.append(DefinitionRecord(parent.module, qualname, owner, kind, span))
        return body

    ## Retain writes that invalidate lexical and direct attribute bindings.
    ## 记录使词法绑定和直接属性绑定失效的写入。
    #
    #  @param scope Active body.
    #  @param node Potential binding syntax.
    #  @return None
    @staticmethod
    def _write(scope, node):
        name = None
        if isinstance(node, ast.Name) and not isinstance(node.ctx, ast.Load):
            name = node.id
        elif isinstance(node, ast.ExceptHandler):
            name = node.name
        elif type(node).__name__ in ('MatchAs', 'MatchStar', 'MatchMapping'):
            name = getattr(node, 'name', None) or getattr(node, 'rest', None)
        elif (isinstance(node, ast.Attribute) and not isinstance(node.ctx, ast.Load)
              and isinstance(node.value, ast.Name)):
            scope.writes.add((node.value.id, node.attr))
        if name:
            # A second write anywhere invalidates the proof, including a later deletion.
            # 任意第二次写入（包括后续删除）均使单次赋值证据失效。
            if name in scope.blocked:
                scope.instances.pop(name, None)
            scope.blocked.add(name)
            if scope.receiver == name:
                scope.receiver = ''

    ## Traverse syntax iteratively without entering defaults, annotations or lambdas.
    ## 迭代遍历语法，排除默认值、注解及匿名函数。
    #
    #  @param tree Parsed module.
    #  @param entry Module index entry.
    #  @param path Project-relative file name.
    #  @param budget Shared build budget.
    #  @return None
    def collect(self, tree, entry, path, budget):
        root = Scope(entry.module_name)
        self.modules.setdefault(root.module, []).append(root)
        for stmt in tree.body:
            if isinstance(stmt, _FUNCTIONS + (ast.ClassDef,)):
                root.direct[stmt.name] = stmt.lineno
            for fact in import_facts(stmt):
                root.direct[fact.python_binding] = stmt.lineno
        stack = [(tree, root, frozenset(), (0, 0))]
        while stack:
            node, scope, hidden, position = stack.pop()
            budget.checkpoint()
            if isinstance(node, (ast.Lambda, ast.arguments)):
                continue
            if isinstance(node, _COMPREHENSIONS):
                stack.extend((expr, scope, mask, position)
                             for expr, mask in _comprehension(node, hidden))
                continue
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                scope.add_import(node, entry.is_package)
                if scope.receiver in scope.imports:
                    scope.receiver = ''
                continue
            if isinstance(node, _FUNCTIONS + (ast.ClassDef, ast.Call)):
                span = SourceSpan.from_ast(path, node)
                if None in span.coordinates:
                    self.diagnostics.append(Diagnostic(path, 'span', 'missing_position',
                                                       span.lineno))
                if not isinstance(node, ast.Call):
                    body = self._define(scope, node, span)
                    stack.extend((node.body[i], body, hidden, (id(node.body), i))
                                 for i in reversed(range(len(node.body))))
                    continue
                if scope.kind == 'function':
                    self.calls.append(Pending(scope, span, node.func, hidden, position))

            if scope.kind == 'function' and isinstance(node, (ast.Assign, ast.AnnAssign)):
                _assignment(scope, node, position)
            self._write(scope, node)
            if isinstance(node, ast.expr):
                stack.extend((child, scope, hidden, position)
                             for child in ast.iter_child_nodes(node))
            else:
                stack.extend((child, scope, hidden, pos)
                             for child, pos in _children(node, position))
