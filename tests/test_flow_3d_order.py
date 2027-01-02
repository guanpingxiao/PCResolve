## @package tests.test_flow_3d_order
#  Check spelling and evidence across different binding scan stacks.
#  核对不同绑定扫描调用栈中的拼写与证据。


import ast

import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.proofs.protocols import syntax_facts
from pcresolve.runtime.limits import AnalysisLimits


PROVIDER = (
    'class V:\n'
    '    def __init__(self, mode): self.mode = mode\n'
    '    def __call__(self, x): return x\n'
    'validate = V(42)\n'
    'def shallow(x): return validate(x)\n'
    'def deep(x): return validate(x)' + ' + 1' * 12 + '\n'
)


@pytest.mark.parametrize('options', [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True},
                                     {'analysis_limits': AnalysisLimits(max_work=None)}])
@pytest.mark.parametrize('escape', [False, True])
def test_unrelated_complex_reference_keeps_initial_state(tmp_path, options, escape):
    if escape:
        pkg = tmp_path / 'pkg'
        pkg.mkdir()
        module = 'provider'
        (pkg / 'factory().py').write_text('from provider import V\n')
        (pkg / '__init__.py').write_text('def other(): sink(f(z' + '.a' * 400 + ').V)\n')
    else:
        module = 'parser-lib'
        (tmp_path / 'r.py').write_text('def other(x): (x' + '+1' * 400 + ').validate\n')
    (tmp_path / (module + '.py')).write_text(PROVIDER)
    expected = {}
    for order in [('deep', 'shallow', 'deep'), ('shallow', 'deep', 'shallow')]:
        analyzer = FlowAnalyzer(project_root=tmp_path, **options)
        for entry in order:
            result = analyzer.analyze(FunctionRef(module, entry), max_depth=2)
            call = result.find_calls(callee_name='validate')[0]
            binding = call.callable_instance_evidence['binding']
            assert binding['status'] == 'source_bound'
            assert binding['receiver_state']['mode']['value'] == 42
            assert binding['runtime_target_confirmed'] is False
            value = result.to_dict(), result.trace_parameter('x')
            assert expected.setdefault(entry, value) == value
        assert (analyzer._instance_references is None) == ('analysis_limits' in options)


@pytest.mark.parametrize('expr', [
    'p.factory(1).V.m', 'p.factory().V', 'p.box[1:3].validate', '(a + b * c).V',
    'p.factory(x for x in y).V', '(a ** b ** c).V', 'x[a, b].V', 'None.V', '(12).V',
    '(lambda: False).V', 'p.f(a=1, **kw).V', '(lambda x: x + 1).V', 'f"{a.b!r}".V',
    '(x if a else y).V',
])
def test_recursive_fallback_preserves_exact_spelling(expr, monkeypatch):
    node = ast.parse(expr, mode='eval').body
    expected = ast.unparse(node)

    def exhausted(_):
        raise RecursionError

    monkeypatch.setattr(ast, 'unparse', exhausted)
    assert syntax_facts.binding_name(node) == expected


@pytest.mark.parametrize('expr', ['factory()', 'box[0]', '(x + y)'])
@pytest.mark.parametrize('target', ['V', 'validate'])
def test_real_complex_escape_survives_fallback(tmp_path, monkeypatch, expr, target):
    pkg = tmp_path / 'pkg'
    pkg.mkdir()
    (pkg / (expr + '.py')).write_text(PROVIDER)
    prefix = '' if expr.startswith('(') else 'alias.'
    (pkg / '__init__.py').write_text(
        'import pkg as alias\ndef other(): sink(' + prefix + expr + '.' + target + ')\n')
    original = ast.unparse

    def fail_complex(node):
        if isinstance(node, ast.Attribute) and node.attr == target:
            raise RecursionError
        return original(node)

    def query():
        analyzer = FlowAnalyzer(project_root=tmp_path)
        result = analyzer.analyze(FunctionRef('pkg.' + expr, 'shallow'))
        call = result.find_calls(callee_name='validate')[0]
        binding = call.callable_instance_evidence['binding']
        assert binding['status'] == 'unconfirmed'
        return result.to_dict(), result.trace_parameter('x')

    baseline = query()
    monkeypatch.setattr(ast, 'unparse', fail_complex)
    assert query() == baseline


@pytest.mark.parametrize('expr, expected', [
    ('p.factory(x).V', {'pkg.factory(x).V'}),
    ('p.factory().V', {'pkg.factory().V'}),
    ('(x + y).V', {'pkg.(x + y).V'}),
    ('p.box[z].V', {'pkg.box[z].V'}),
])
def test_unrenderable_candidate_boundaries(expr, expected):
    node = ast.parse(expr, mode='eval').body
    modules = ['pkg.factory()', 'pkg.factory(x)', 'pkg.box[z]', 'pkg.other-name']
    if expr.startswith('('):
        modules = ['pkg.(x + y)', 'pkg.box[z]', 'pkg.other-name']
    assert set(syntax_facts.uncertain_bindings(node, modules)) == expected


def test_unresolved_candidate_still_blocks_proof(tmp_path, monkeypatch):
    pkg = tmp_path / 'pkg'
    pkg.mkdir()
    (pkg / 'factory(x).py').write_text(PROVIDER)
    (pkg / '__init__.py').write_text('def other(): sink(factory(x).validate)\n')
    original = ast.unparse

    def unavailable(node):
        if isinstance(node, ast.Attribute) and node.attr == 'validate':
            raise ValueError
        return original(node)

    monkeypatch.setattr(ast, 'unparse', unavailable)
    analyzer = FlowAnalyzer(project_root=tmp_path)
    result = analyzer.analyze(FunctionRef('pkg.factory(x)', 'shallow'))
    call = result.find_calls(callee_name='validate')[0]
    binding = call.callable_instance_evidence['binding']
    assert binding['status'] == 'unconfirmed'
    assert binding['receiver_state'] == {}
    assert any(i['reason'] == 'callable_instance_visible_write_or_escape'
               for i in binding['issues'])
    assert analyzer._instance_references is None
