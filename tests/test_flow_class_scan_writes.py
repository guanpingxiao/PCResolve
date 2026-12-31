## @package tests.test_flow_class_scan_writes
#  Check lazy class write scans across queries on one source generation.
#  验证同一源码代次中的普通类写入扫描按需复用。


import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.index import definitions
from pcresolve.runtime.limits import AnalysisLimits


class ScanLog(FlowAnalyzer):
    def _class_binding_write_scan(self, include_escapes, private_result):
        self.calls.append((include_escapes, private_result is not None))
        return super()._class_binding_write_scan(include_escapes, private_result)


@pytest.mark.parametrize('options', [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True}])
def test_queries_only_materialize_writes_on_demand(tmp_path, options):
    source = tmp_path / 'factory.py'
    source.write_text('class Box:\n    def __init__(self, x): self.x = x\n'
                      'def first(x): return Box(x)\ndef second(x): return Box(x)\n'
                      'def idle(x): return x\n')
    flow = ScanLog(project_root=tmp_path, **options)
    flow.calls = []
    idle = FunctionRef('factory', 'idle')
    flow.analyze(idle)
    assert not flow.calls
    answers = []
    for name in ('first', 'second', 'first'):
        ref = FunctionRef('factory', name)
        result = flow.analyze(ref)
        answers.append(result.to_dict())
        assert answers[-1] == FlowAnalyzer(project_root=tmp_path).analyze(ref).to_dict()
        assert flow._class_binding_write_cache == ([], False)
        flow.analyze(idle)
        assert flow._class_binding_write_cache is None
    assert answers[0] == answers[2]
    assert flow.calls == [(False, False)]

    flow.analysis_limits = AnalysisLimits(max_work=None)
    for name in ('first', 'second'):
        flow.analyze(FunctionRef('factory', name))
    assert flow.calls == [(False, False)] * 3


@pytest.mark.parametrize('limit, count, truncated', [(2, 0, True), (4, 1, True),
                                                     (1000000, 2, False)])
def test_ordered_prefix_and_fresh_lists(tmp_path, monkeypatch, limit, count, truncated):
    monkeypatch.setattr(definitions, '_CLASS_BINDING_NODE_LIMIT', limit)
    (tmp_path / 'model.py').write_text('class T: pass\nT.x = 1\ndel T.x\n')
    flow = ScanLog(project_root=tmp_path)
    flow.calls = []
    flow._index()
    first = flow._class_binding_writes()
    assert len(first[0]) == count and first[1] is truncated
    expected = first[0][:]
    first[0].clear()
    assert flow._class_binding_writes() is first
    flow._index()
    again = flow._class_binding_writes()
    assert again == (expected, truncated)
    assert again[0] is not first[0]
    assert all(old[-1] is new[-1] for old, new in zip(expected, again[0]))
    assert flow.calls == [(False, False)]

    flow._class_binding_writes(private_result=lambda *args: True)
    flow._class_binding_writes(include_escapes=True)
    assert flow.calls[1:] == [(False, True), (True, False)]
    monkeypatch.setattr(definitions, '_CLASS_BINDING_NODE_LIMIT', limit + 1)
    flow._index()
    flow._class_binding_writes()
    assert flow.calls[3:] == [(False, False)]


def test_failed_scan_and_failed_rebuild_cannot_warm_writes(tmp_path, monkeypatch):
    path = tmp_path / 'a.py'
    path.write_text('class C: pass\nC.x = 1\nunknown.y = 1\n')
    flow = ScanLog(source_files=[path], import_roots=[tmp_path])
    flow.calls = []
    flow._index()

    def fail(*args):
        raise RuntimeError('interrupted')

    with monkeypatch.context() as patch:
        patch.setattr(flow, '_class_symbol', fail)
        with pytest.raises(RuntimeError, match='interrupted'):
            flow._class_binding_writes()
    assert flow._class_binding_write_cache is None
    assert not flow._class_binding_escape_scan
    for _ in range(2):
        flow._index()
        assert flow._class_binding_writes()[0][0][1] == 'x'
    assert len(flow.calls) == 2

    path.write_text('class C: pass\nC.y = 1\n')
    with monkeypatch.context() as patch:
        patch.setattr(flow, '_collect_file_index', fail)
        with pytest.raises(RuntimeError, match='interrupted'):
            flow._index()
    for _ in range(2):
        flow._index()
        assert flow._class_binding_writes()[0][0][1] == 'y'
    assert len(flow.calls) == 3
