## @package pcresolve.flow.proofs.protocols.syntax_facts
#  Inspect source-only syntax structure.
#
#
#  Source-only AST structure, independent of namespace and value-flow judgments.
#  仅描述源码 AST 结构，不依赖命名空间或数据流判断。



import ast
from collections import deque
from dataclasses import dataclass
from types import MappingProxyType

from pcresolve.facts.import_facts import import_facts


## Replay the interpreter's expression formatting without recursive child dispatch.
## 复用解释器的表达式格式化规则，迭代调度子节点。
#
#  The same formatter owns precedence, quoting and parentheses throughout the walk.
#  优先级、引号和括号均由同一格式化器处理，避免另写一套语法规则。
class _BindingUnparser(getattr(ast, '_Unparser', object)):

    ## Defer children in place among the surrounding punctuation.
    ## 将子节点按原位置暂存在前后标点之间。
    #
    #  @param node Expression child or list of children.
    #  @return None.
    def traverse(self, node):
        # The formatter inspects the argument buffer to distinguish "lambda:".
        # 参数列表须当场展开，否则空参数也会使格式化器插入空格。
        if isinstance(node, ast.expr):
            self._source.append(node)
        else:
            super().traverse(node)

    ## Expand deferred children in emission order using an explicit stack.
    ## 使用显式栈按输出次序展开暂存的子节点。
    #
    #  @param node Root of the expression.
    #  @return Spelling, or None if this interpreter lacks the traversal hook.
    def visit(self, node):
        if not hasattr(super(), 'traverse'):
            return None
        pending = [node]
        result = []
        while pending:
            item = pending.pop()
            if isinstance(item, str):
                result.append(item)
            else:
                self._source = []
                super().traverse(item)
                pending.extend(reversed(self._source))
        return ''.join(result)


## Retry only stack exhaustion, retaining uncertainty for unrenderable literals.
## 仅对栈耗尽重试，无法转换的字面量仍保留不确定性。
#
#  @param node First attribute on a complex root.
#  @return Compatible spelling or None if it cannot be established.
def _complex_binding(node):
    try:
        return ast.unparse(node)
    except RecursionError:
        pass
    except ValueError:
        return None
    try:
        return _BindingUnparser().visit(node)
    except (RecursionError, ValueError):
        return None


## Spell a binding expression without recursively rendering its attribute chain.
## 迭代提取绑定表达式的属性链，避免递归转换普通限定名。
#
#  @param node Name or attribute expression from a binding scan.
#  @return Compatible spelling, or None for an unrenderable complex root.
def binding_name(node):
    if isinstance(node, ast.Name):
        return node.id
    parts = []
    while isinstance(node.value, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    if isinstance(node.value, ast.Name):
        parts.extend((node.attr, node.value.id))
    else:
        # Keep the first attribute for precedence, parentheses and integer spacing.
        # 保留最内层属性，由原转换规则处理括号、优先级及数字后的空格。
        spelling = _complex_binding(node)
        if spelling is None:
            return None
        parts.append(spelling)
    return '.'.join(reversed(parts))


## Bound possible spellings after a complex root failed to render.
## 复杂根转换失败时，按已知属性后缀限定仍可能匹配的非标准模块名。
#
#  @param node Unrenderable attribute expression.
#  @param modules Indexed module names.
#  @return Possible qualified names for uncertainty checks only.
def uncertain_bindings(node, modules):
    parts = []
    while isinstance(node, ast.Attribute):
        parts.append(node.attr)
        node = node.value
    suffix = '.' + '.'.join(reversed(parts))
    # Import substitution cannot remove delimiters inside a call or subscript.
    # 首段导入替换不会消除调用或下标的定界符。
    for module in dict.fromkeys(prefix for name in modules for prefix in _prefixes(name)):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            digits = module.rpartition('.')[2].rstrip(' ')
            if not (module.endswith(' ') and digits.isdecimal()
                    and len(digits) * 4 >= node.value.bit_length()):
                continue
        elif module.rpartition('.')[2].isidentifier():
            continue
        elif isinstance(node, ast.Call):
            # A first-component alias cannot change the final call's argument list.
            # 首段别名替换不改变最外层调用是否有实参。
            empty = not node.args and not node.keywords
            if not module.endswith(')') or module.endswith('()') != empty:
                continue
        elif isinstance(node, (ast.BinOp, ast.BoolOp, ast.UnaryOp, ast.Compare, ast.IfExp)):
            if not module.endswith(')'):
                continue
        elif isinstance(node, ast.Subscript) and not module.endswith(']'):
            continue
        yield module + suffix


## Yield the module and its namespace parents, including implicit packages.
## 枚举模块和上层命名空间，包括没有初始化文件的包。
#
#  @param module Indexed dotted module name.
#  @return Nonempty prefixes of that name.
def _prefixes(module):
    while module:
        yield module
        module = module.rpartition('.')[0]


## A requested syntax walk exceeded its caller's node allowance.
## 请求的语法遍历超过调用方允许的节点数量。
class SyntaxLimit(Exception):
    pass


## Immutable structure in statement order, with breadth-first order per statement.
## 按语句顺序排列、每条语句内部广度优先的不可变结构。
@dataclass(frozen=True)
class BodySyntax:
    nodes: tuple
    parents: object
    imports: tuple


## Capture source structure without evaluating names or selecting analysis policy.
## 捕获源码结构，不求值名称或选择分析策略。
#
#  @param body Ordered top-level statements from an immutable source document.
#  @param limit Maximum nodes, including repeated singleton context/operator nodes.
#  @return Read-only nodes, last-parent lookup and ordered import syntax facts.
def body_syntax(body, limit):
    nodes, parents, imports = [], {}, []
    for statement in body:
        pending = deque([statement])
        while pending:
            node = pending.popleft()
            # Count repeated AST singleton nodes as visits, not unique identities.
            # 重复出现的 AST 单例节点按访问次数计数，而非按身份去重。
            if len(nodes) >= limit:
                raise SyntaxLimit()
            nodes.append(node)
            for child in ast.iter_child_nodes(node):
                parents[child] = node
                pending.append(child)
            if isinstance(node, (ast.Import, ast.ImportFrom)):
                imports.extend(import_facts(node))
    return BodySyntax(tuple(nodes), MappingProxyType(parents), tuple(imports))
