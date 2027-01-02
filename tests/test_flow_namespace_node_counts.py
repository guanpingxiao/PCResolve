## @package tests.test_flow_namespace_node_counts
#  Check first-pass accounting, incomplete scans and source generation changes.
#  验证首轮计数、未完成扫描与源码代次变化。


import ast
import os
from unittest.mock import patch

import pytest

from pcresolve import FlowAnalyzer, FunctionRef, SourceSpan
from pcresolve.flow.proofs.protocols import _runtime_namespace as runtime
from pcresolve.frontend.source_snapshot import SourceStore
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimitExceeded, AnalysisLimits


MODES = [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True}]
CODE = 'def f(x): return g(x)\ndef g(x): return x\n'


def indexed(root, *sources):
    for i, text in enumerate(sources):
        (root / f'm{i}.py').write_text(text, encoding='utf8')
    flow = FlowAnalyzer(project_root=root)
    flow._index()
    return flow


def sizes(flow):
    return {path: sum(1 for st in body for _ in ast.walk(st))
            for bodies in flow.module_bodies.values() for path, body in bodies}


@pytest.mark.parametrize('extra', ['', 'def g():\n    def h(): return x\n    return h\n'])
def test_count_statement_visits_without_an_extra_walk(tmp_path, extra):
    flow = indexed(tmp_path, '', 'x = a + b + a + b\n', 'import builtins\n', extra, 'x =')
    assert flow.index_boundaries[0]['reason'] == 'source_unavailable'
    assert flow.index_boundaries[0]['file_path'] == str(tmp_path / 'm4.py')
    flow.module_bodies['m0'].extend(flow.module_bodies.pop('m1'))
    counts = sizes(flow)
    total = sum(counts.values())
    del counts[str(tmp_path / 'm2.py')]
    assert counts[str(tmp_path / 'm0.py')] == 0
    assert flow._runtime_namespace_cache is False
    with patch.object(ast, 'walk', wraps=ast.walk) as walk:
        result = runtime.writes(flow)
        assert type(result) is tuple and len(result) == 2
        assert runtime.writes(flow) is result
        assert walk.call_count == sum(len(body) for v in flow.module_bodies.values()
                                      for _, body in v)
    assert getattr(flow, '_namespace_node_counts', None) == (total, counts)


@pytest.mark.parametrize('source', [
    'import builtins', 'import sys, builtins as b\nb.property = f', 'import builtins\nf(builtins)',
    'from builtins import property as p', 'from builtins import *', 'from .builtins import x',
    'def f():\n    import builtins as b', 'import 𝐛uiltins', 'from 𝐛uiltins import x',
])
def test_whole_sensitive_file_is_counted_but_not_skippable(tmp_path, source):
    flow = indexed(tmp_path, 'x = 1\n' + source, 'import sys as builtins\nx = "builtins"')
    both = sizes(flow)
    assert runtime.writes(flow) is not None
    safe = str(tmp_path / 'm1.py')
    assert flow._namespace_node_counts == (sum(both.values()), {safe: both[safe]})


@pytest.mark.parametrize('second', [False, True])
def test_limit_error_and_budget_leave_no_partial_counts(tmp_path, second):
    flow = indexed(tmp_path, CODE)
    n = sum(sizes(flow).values())
    stop = n if second else n - 1
    with patch.object(runtime, '_LIMIT', stop):
        assert runtime.writes(flow) is None
    assert flow._runtime_namespace_cache is None
    assert flow._namespace_node_counts is None
    assert runtime.writes(flow) is None
    flow._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=stop))
    flow._index()
    flow._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=stop))
    with pytest.raises(AnalysisLimitExceeded) as exc:
        runtime.writes(flow)
    assert (exc.value.reason, exc.value.work) == ('work', stop + 1)
    assert flow._runtime_namespace_cache is flow._namespace_node_counts is None
    flow._analysis_budget = None
    flow._index()
    assert runtime.writes(flow) is None
    flow._runtime_namespace_cache = False
    target = ast if second else runtime
    name = 'iter_child_nodes' if second else 'import_facts'
    original = getattr(target, name)

    def interrupt(node):
        if not second or interrupt.calls >= n:
            raise RuntimeError('interrupted')
        interrupt.calls += 1
        return original(node)

    interrupt.calls = 0
    with patch.object(target, name, interrupt), pytest.raises(RuntimeError, match='interrupted'):
        runtime.writes(flow)
    assert flow._runtime_namespace_cache is flow._namespace_node_counts is None


@pytest.mark.parametrize('mode', MODES)
def test_generation_order_and_store_isolation(tmp_path, mode):
    path = tmp_path / 'm.py'
    path.write_text(CODE)
    store = SourceStore()
    args = dict(project_root=tmp_path, source_store=store, **mode)
    flow = FlowAnalyzer(**args)
    flow._index()
    result = runtime.writes(flow)
    old = flow._namespace_node_counts
    for entry in 'fggf':
        flow.analyze(FunctionRef('m', entry))
        assert runtime.writes(flow) is result and flow._namespace_node_counts is old
    other = FlowAnalyzer(**args)
    other._index()
    runtime.writes(other)
    assert other._namespace_node_counts == old and other._namespace_node_counts is not old
    stat = path.stat()
    path.write_text(CODE.replace('return x', 'return 2'))
    os.utime(path, ns=(stat.st_atime_ns, stat.st_mtime_ns))
    flow._index()
    assert (flow._namespace_node_counts is old) == mode.get('fixed_snapshot', False)
    runtime.writes(flow)
    add = tmp_path / 'new.py'
    add.write_text('import builtins')
    flow.add_files([add])
    flow._index()
    assert flow._namespace_node_counts is None
    runtime.writes(flow)
    flow.roots = list(reversed([*flow.roots, str(tmp_path.parent)]))
    flow._index()
    assert flow._namespace_node_counts is None
    runtime.writes(flow)
    flow.roots.reverse()
    flow._index()
    assert flow._namespace_node_counts is None


@pytest.mark.parametrize('mode', MODES)
def test_failed_read_then_interrupted_index(tmp_path, mode):
    path = tmp_path / 'm.py'
    path.write_text(CODE)
    flow = FlowAnalyzer(project_root=tmp_path, **mode)
    flow._index()
    runtime.writes(flow)
    path.unlink()
    flow._index()
    if mode.get('fixed_snapshot'):
        assert flow._namespace_node_counts
        flow = FlowAnalyzer(source_files=[path], import_roots=[tmp_path], **mode)
        flow._index()
    assert flow.index_boundaries and not flow._namespace_node_counts
    runtime.writes(flow)
    assert flow._namespace_node_counts == (0, {})
    path.write_text(CODE)
    with patch.object(flow, '_collect_file_index', side_effect=RuntimeError('stop')):
        with pytest.raises(RuntimeError, match='stop'):
            flow._index()
    assert flow._namespace_node_counts is flow._indexed_snapshot is None
    flow._index()
    assert runtime.writes(flow) and flow._namespace_node_counts[0] > 0


@pytest.mark.parametrize('limited', [False, True])
def test_expansion_and_source_call_protocol(tmp_path, limited):
    flow = indexed(tmp_path, CODE)
    flow.analysis_limits = AnalysisLimits() if limited else None
    caller = FunctionRef('m0', 'f')
    result = flow.analyze(caller, max_depth=1)
    runtime.writes(flow)
    old = flow._namespace_node_counts
    assert (old is None) == limited
    for isolate in (True, False):
        assert flow.expand(result, result.calls[0].id, isolate=isolate).functions
        assert flow._namespace_node_counts is old
    call = ast.parse(CODE).body[0].body[0].value
    flow.source_call_protocol(caller, SourceSpan.from_ast(str(tmp_path / 'm0.py'), call))
    assert flow._namespace_node_counts is old


def test_metered_writes_do_not_backfill_on_unmetered_hit(tmp_path):
    flow = indexed(tmp_path, CODE)
    runtime.writes(flow)
    work = 2 * sum(sizes(flow).values())
    for limit in (work - 1, work, work + 1, None):
        flow._analysis_budget = AnalysisBudget(AnalysisLimits())
        flow._index(preserve_source_facts=True)
        assert flow._namespace_node_counts is None
        flow._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=limit))
        if limit == work - 1:
            with pytest.raises(AnalysisLimitExceeded) as error:
                runtime.writes(flow)
            assert error.value.reason == 'work' and error.value.work == work
            continue
        result = runtime.writes(flow)
        assert result and flow._analysis_budget.work == work
        flow._analysis_budget = None
        flow._index()
        with patch.object(ast, 'walk', side_effect=AssertionError):
            assert runtime.writes(flow) is result
        assert flow._namespace_node_counts is None
