## @package tests.test_flow_global_rebindings
#  Verify generation-local evidence and cooperative work accounting.
#
#
#  Keep source facts isolated from mutable result records.
#  使源码事实与可变结果记录相互隔离。


import copy

import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.runtime.limits import AnalysisLimits, AnalysisLimitExceeded


ENTRY = FunctionRef('main', 'f')
CODE = 'def f(x): return x\n'
WRITE = 'def reset():\n    global flag\n    flag = 1\n'


def facts(flow):
    return flow.analyze(ENTRY).inputs['module_global_rebindings']


def test_records_are_owned_by_the_result_and_refresh_with_sources(tmp_path):
    (tmp_path / 'main.py').write_text(CODE + WRITE + WRITE.replace('reset', 'more'))
    other = tmp_path / 'other.py'
    other.write_text(WRITE)
    flow = FlowAnalyzer(project_root=tmp_path)
    original = copy.deepcopy(facts(flow))
    assert [len(v['declarations']) for v in original] == [2, 1]
    for _ in range(2):
        rows = facts(flow)
        assert rows == original
        rows[0]['declarations'][0]['lineno'] = -1
        rows[1]['source_hash'] = 'invalid'
        rows.pop()
    assert facts(flow) == original
    other.write_text(WRITE.replace('flag', 'next_flag'))
    assert facts(flow)[1]['name'] == 'next_flag'
    other.write_text('')
    assert facts(flow) == original[:1]
    other.write_text(WRITE)
    assert facts(flow) == original


def test_work_limit_is_still_charged_after_an_unlimited_query(tmp_path):
    (tmp_path / 'main.py').write_text(CODE + WRITE)
    flow = FlowAnalyzer(project_root=tmp_path)
    expected = facts(flow)
    flow.analysis_limits = AnalysisLimits()
    assert facts(flow) == expected
    work = flow._analysis_budget.work
    flow.analysis_limits = AnalysisLimits(max_work=work - 1)
    with pytest.raises(AnalysisLimitExceeded) as exc:
        facts(flow)
    assert (exc.value.reason, exc.value.work) == ('work', work)
    flow.analysis_limits = AnalysisLimits(max_work=work)
    assert facts(flow) == expected
    flow.analysis_limits = None
    assert facts(flow) == expected


@pytest.mark.parametrize('extra', ['', WRITE])
def test_rebinding_scan_once_per_complete_index(tmp_path, extra):
    path = tmp_path / 'main.py'
    path.write_text(CODE + extra)
    flow = FlowAnalyzer(project_root=tmp_path)
    flow._index()
    assert flow._global_rebinding_cache is None
    first = facts(flow)
    template = flow._global_rebinding_cache
    assert first == template and first is not template
    assert facts(flow) == first
    assert flow._global_rebinding_cache is template
    path.write_text(CODE + extra + '\n')
    flow._index()
    assert flow._global_rebinding_cache is None
    assert len(facts(flow)) == len(first)
    assert flow._global_rebinding_cache is not template
