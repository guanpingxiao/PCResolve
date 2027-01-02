## @package tests.test_flow_namespace_shortcut
#  Preserve ordered exceptions and semantic scans around the namespace node limit.
#  保持命名空间节点上限附近的异常顺序和语义扫描。


import ast
import builtins
import types
from unittest.mock import patch

import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.proofs.protocols import _property_namespace as prop
from pcresolve.flow.proofs.protocols import _runtime_namespace as runtime
from pcresolve.flow.proofs.protocols.syntax_facts import SyntaxLimit
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimits


OWNER = FunctionRef('m0', 'f')
SENSITIVE = 'import builtins as b\nb.property = None\n'
CHECK = prop._stable_builtin_namespace


def project(root, *sources):
    for i, text in enumerate(sources):
        (root / f'm{i}.py').write_text(text, encoding='utf8')
    flow = FlowAnalyzer(project_root=root)
    flow._index()
    return flow


def bodies(flow):
    return [body for group in flow.module_bodies.values() for _, body in group]


def size(body):
    return sum(1 for stmt in body for _ in ast.walk(stmt))


def exhausted(flow, key=('property',)):
    with pytest.raises(prop._ClassEffectLimit) as err:
        CHECK(flow, OWNER, key)
    assert isinstance(err.value.__context__, SyntaxLimit)
    assert not flow._property_namespace_premises


@pytest.mark.parametrize('warm', [False, True])
@pytest.mark.parametrize('delta', [-1, 0, 1])
@pytest.mark.parametrize('key', [('property',), ('type', 'object'), ('isinstance',)])
def test_total_includes_sensitive_even_when_safe_sum_fits(tmp_path, monkeypatch, delta, warm, key):
    flow = project(tmp_path, 'x = 1', SENSITIVE, 'pass')
    first, sensitive, last = bodies(flow)
    total = sum(map(size, bodies(flow)))
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', total - delta)
    if warm:
        for body in bodies(flow):
            flow._syntax_facts(body, total)
    runtime.writes(flow)
    with patch.object(flow, '_syntax_facts', wraps=flow._syntax_facts) as syntax:
        if delta > 0:
            exhausted(flow, key)
            syntax.assert_called_once_with(sensitive, size(sensitive))
        else:
            result = CHECK(flow, OWNER, key)
            assert result == ('property' not in key, tuple(sorted(flow.files)))
            assert [c.args[0] for c in syntax.call_args_list] == [first, sensitive, last]
            assert CHECK(flow, OWNER, key[::-1]) is result and syntax.call_count == 3


@pytest.mark.parametrize('limit', [1, 2, 3, 4])
def test_ordinary_file_crosses_or_exactly_fills_allowance(tmp_path, monkeypatch, limit):
    flow = project(tmp_path, 'x = 1', '', 'pass')
    assert list(map(size, bodies(flow))) == [4, 0, 1]
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', limit)
    runtime.writes(flow)
    with patch.object(flow, '_syntax_facts', wraps=flow._syntax_facts) as syntax:
        exhausted(flow)
        syntax.assert_not_called()
    assert not flow._syntax_fact_cache


@pytest.mark.parametrize('remaining', [0, 1, 2, 3])
def test_sensitive_boundary_and_earlier_exceptions(tmp_path, monkeypatch, remaining):
    flow = project(tmp_path, 'pass', SENSITIVE, 'pass')
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', remaining + 1)
    runtime.writes(flow)
    with patch.object(flow, '_syntax_facts', wraps=flow._syntax_facts) as syntax:
        exhausted(flow)
        syntax.assert_called_once_with(bodies(flow)[1], remaining)
    with patch.object(flow, '_syntax_facts', side_effect=ValueError('prior')) as syntax:
        with pytest.raises(ValueError, match='prior'):
            CHECK(flow, OWNER)
        syntax.assert_called_once_with(bodies(flow)[1], remaining)


def test_no_eager_scan_no_missing_counts_and_premise_priority(tmp_path, monkeypatch):
    flow = project(tmp_path, 'pass', SENSITIVE)
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', 1)
    with patch.object(runtime, 'writes', side_effect=AssertionError):
        exhausted(flow)
    assert flow._runtime_namespace_cache is False
    runtime.writes(flow)
    flow._namespace_node_counts = None
    with patch.object(flow, '_syntax_facts', wraps=flow._syntax_facts) as syntax:
        exhausted(flow)
        assert syntax.call_count == 2
        prior = True, ('old',)
        flow._property_namespace_premises = {('property',): prior}
        assert CHECK(flow, OWNER) is prior and syntax.call_count == 2


@pytest.mark.parametrize('guard', ['hook', 'subclass', 'unknown', 'pending', 'budget'])
def test_shortcut_requires_success_and_plain_builtins(tmp_path, monkeypatch, guard):
    flow = project(tmp_path, 'pass', 'from builtins import missing')
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', 1)
    runtime.writes(flow)
    if guard == 'hook':
        monkeypatch.setattr(builtins, '__getattr__', lambda name: None, raising=False)
    if guard == 'subclass':
        subclass = type('Derived', (types.ModuleType,), {})
        monkeypatch.setattr(prop, 'builtins', subclass('custom'))
    if guard in ('unknown', 'pending'):
        flow._runtime_namespace_cache = None if guard == 'unknown' else False
    if guard == 'budget':
        flow._analysis_budget = AnalysisBudget(AnalysisLimits())
    with patch.object(flow, '_syntax_facts', wraps=flow._syntax_facts) as syntax:
        with pytest.raises(prop._ClassEffectLimit):
            CHECK(flow, OWNER)
        assert syntax.call_count == 2
        if guard == 'budget':
            assert flow._analysis_budget.work == 1


def test_dynamic_lookup_precedes_later_exhaustion(tmp_path, monkeypatch):
    flow = project(tmp_path, 'pass', 'from builtins import missing', 'pass')
    monkeypatch.setattr(prop, '_PROPERTY_NAMESPACE_NODE_LIMIT', 3)
    runtime.writes(flow)
    module = types.ModuleType('builtins')
    module.__getattr__ = lambda name: 1 / 0
    monkeypatch.setattr(prop, 'builtins', module)
    with pytest.raises(ZeroDivisionError):
        CHECK(flow, OWNER, ('type',))
    assert not flow._property_namespace_premises
