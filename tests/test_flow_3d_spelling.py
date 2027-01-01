## @package tests.test_flow_3d_spelling
#  Exercise cold and warmed binding scans without varying the interpreter's recursion limit.
#  保持解释器的递归上限不变，验证首次扫描和预热后的绑定结果。


import ast

import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.proofs.protocols import syntax_facts


PROVIDER = (
    'class Validator:\n'
    '    def __init__(self, mode): self.mode = mode\n'
    '    def __call__(self, data): return data\n'
)
OPTIONS = [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True}]


@pytest.mark.parametrize('options', OPTIONS)
@pytest.mark.parametrize('escape', [False, True])
@pytest.mark.parametrize('depth', [320, 425])
def test_deep_query_does_not_depend_on_scan_order(tmp_path, options, escape, depth):
    if escape:
        (tmp_path / 'provider.py').write_text(PROVIDER + 'validate = Validator("Y")\n')
        body = ('from provider import validate\n'
                'def first(x): return validate(x)\n'
                'def deep(x): return validate(x)')
        statement = 'sink(other' + '.a' * depth + ')'
    else:
        body = ('class Box:\n'
                '    def __init__(self, value): self.value = value\n'
                'def first(x): return Box(x)\n'
                'def deep(x): return Box(x).value')
        statement = 'x = other' + '.a' * depth
    (tmp_path / 'client.py').write_text(body + ' + 1' * 20 + '\n')
    (tmp_path / 'refs.py').write_text('def unused(sink, other):\n    ' + statement + '\n')
    expected = {}
    for order in [('deep',), ('first', 'deep'), ('deep', 'first', 'deep')]:
        analyzer = FlowAnalyzer(project_root=tmp_path, **options)
        for entry in order:
            result = analyzer.analyze(FunctionRef('client', entry), max_depth=2)
            call = result.find_calls(callee_name='validate' if escape else 'Box')[0]
            binding = (call.callable_instance_evidence['binding'] if escape
                       else call.constructor_bindings[0])
            assert binding['status'] == 'source_bound'
            assert binding['runtime_target_confirmed'] is False
            value = result.to_dict(), result.trace_parameter('x')
            assert expected.setdefault(entry, value) == value


@pytest.mark.parametrize('expr', ['factory().V.m', 'a[0].V', 'None.V', '𝑨.𝑩', 'a.b.c'])
def test_spelling_agrees_with_the_original_expression(expr):
    node = ast.parse(expr, mode='eval').body
    assert syntax_facts.binding_name(node) == ast.unparse(node)


def test_no_unparse_for_simple_chains(monkeypatch):
    node = ast.Name(id='value', ctx=ast.Load())
    for _ in range(1500):
        node = ast.Attribute(value=node, attr='part', ctx=ast.Load())
    monkeypatch.setattr(ast, 'unparse', lambda n: pytest.fail('recursive conversion'))
    assert syntax_facts.binding_name(node) == 'value' + '.part' * 1500


@pytest.mark.parametrize('context', ['{}', 'x = {}', '{}(x)', 'sink({})'])
def test_large_integer_keeps_later_writes_and_escapes(tmp_path, context):
    text = context.format('(0x' + 'f' * 5000 + ').attribute')
    (tmp_path / 'provider.py').write_text(PROVIDER + 'validate = Validator("Y")\n')
    (tmp_path / 'client.py').write_text('from provider import validate\n'
                                       'def entry(x): return validate(x)\n')
    (tmp_path / 'refs.py').write_text(
        'from provider import validate, Validator\n'
        'def unused(sink, x):\n    ' + text + '\n    Validator.after = x\n    sink(validate)\n')
    a = FlowAnalyzer(project_root=tmp_path)
    result = a.analyze(FunctionRef('client', 'entry'))
    for escape in (False, True):
        writes, cut = a._class_binding_writes(escape)
        assert not cut
        assert any(c.qualname == 'Validator' and attr == 'after' for c, attr, *_ in writes)
    call = result.find_calls(callee_name='validate')[0]
    binding = call.callable_instance_evidence['binding']
    assert binding['status'] == 'unconfirmed'
    assert any(issue['reason'] == 'callable_instance_visible_write_or_escape'
               for issue in binding['issues'])


def test_dynamic_attribute_alias_and_deletion(tmp_path):
    (tmp_path / 'provider.py').write_text(PROVIDER)
    (tmp_path / 'client.py').write_text(
        'import builtins as b\nfrom provider import Validator as V\n'
        'def unused():\n'
        '    b.setattr(V, "a", 1)\n    b.delattr(V, "b")\n'
        '    V.__dict__["c"] = 1\n    del V.d\n')
    a = FlowAnalyzer(project_root=tmp_path)
    a._index()
    writes, cut = a._class_binding_writes()
    assert not cut and [w[1] for w in writes] == ['a', 'b', '*', 'd']


def test_compatibility_does_not_swallow_unrelated_exceptions(monkeypatch):
    node = ast.parse('factory().f', mode='eval').body
    monkeypatch.setattr(ast, 'unparse', lambda n: 1 / 0)
    with pytest.raises(ZeroDivisionError):
        syntax_facts.binding_name(node)
