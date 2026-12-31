## @package tests.test_flow_fixed_snapshot
#  Verify opt-in primary source reuse without sharing query state.
#
#
#  Cover freshness, failure recovery and isolation of shared source stores.
#  覆盖源码刷新、构建失败恢复与共享源码存储的隔离。


import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.frontend.source_snapshot import FLOW_SOURCE, OWNERSHIP_SOURCE, SourceStore
from pcresolve.runtime.limits import AnalysisLimitExceeded, AnalysisLimits


ENTRY = FunctionRef('main', 'f')
CODE = 'def f(x): return g(x)\ndef g(x): return x\n'


class CountingStore(SourceStore):
    def __init__(self):
        super().__init__()
        self.reads = []

    def read_document(self, path, policy, budget=None):
        self.reads.append(path)
        return super().read_document(path, policy, budget)


@pytest.mark.parametrize('invalid', [None, 0, 1, 'yes', []])
def test_snapshot_opt_in_is_strict(tmp_path, invalid):
    with pytest.raises(ValueError, match='fixed_snapshot'):
        FlowAnalyzer(project_root=tmp_path, fixed_snapshot=invalid)


@pytest.mark.parametrize('project', [False, True])
def test_lazy_reuse_resets_queries_and_observes_scope_changes(tmp_path, project):
    path = tmp_path / 'main.py'
    path.write_text(CODE)
    store = CountingStore()
    inputs = {'project_root': tmp_path} if project else {'source_files': [path]}
    flow = FlowAnalyzer(**inputs, import_roots=[tmp_path, tmp_path / 'nested'],
                        source_store=store, fixed_snapshot=True)
    assert not store.reads
    first = flow.analyze(ENTRY)
    saved = first.to_dict()
    flow.add_files([path])
    flow.analyze(FunctionRef('main', 'g'), max_depth=2, max_functions=1)
    assert flow.analyze(ENTRY).to_dict() == saved
    flow.expand(first, first.calls[0].id, isolate=True, preserve_lineage=True)
    assert first.to_dict() == saved
    assert store.reads == [str(path)]
    flow.roots.reverse()
    flow.analyze(ENTRY)
    assert len(store.reads) == 2
    extra = tmp_path / 'extra.py'
    extra.write_text('def other(): pass\n')
    flow.add_files([extra])
    with pytest.raises(ValueError, match='Sources changed'):
        flow.expand(first, first.calls[0].id)
    assert set(flow.analyze(ENTRY).inputs['sha256']) == {str(path), str(extra)}
    assert len(store.reads) == 4
    flow.analysis_limits = AnalysisLimits()
    flow.analyze(ENTRY)
    flow.analyze(ENTRY)
    assert len(store.reads) == 8


def test_shared_store_keeps_refreshing_default_consumers(tmp_path):
    path = tmp_path / 'main.py'
    path.write_text(CODE)
    store = CountingStore()
    opts = dict(project_root=tmp_path, source_store=store)
    fixed = FlowAnalyzer(**opts, fixed_snapshot=True)
    default = FlowAnalyzer(**opts)
    old = fixed.analyze(ENTRY)
    assert default.analyze(ENTRY).to_dict() == old.to_dict()
    other = tmp_path / 'other.py'
    other.write_text('def extra(): pass\n')
    default.add_files([other])
    path.write_text(CODE.replace('return x', 'return 1'))
    new = default.analyze(ENTRY)
    assert old.inputs['sha256'][str(path)] != new.inputs['sha256'][str(path)]
    assert fixed.analyze(ENTRY).to_dict() == old.to_dict()
    assert FlowAnalyzer(**opts, fixed_snapshot=True).analyze(ENTRY).to_dict() == new.to_dict()


def test_failed_reads_and_interrupted_builds_are_retried(tmp_path, monkeypatch):
    path = tmp_path / 'main.py'
    path.write_text(CODE)
    missing = tmp_path / 'late.py'
    flow = FlowAnalyzer(source_files=[path, missing], import_roots=[tmp_path],
                        fixed_snapshot=True)
    first = flow.analyze(ENTRY)
    assert any(b['reason'] == 'source_unavailable' for b in first.boundaries)
    missing.write_text('def reset():\n    global flag\n    flag = 1\n')
    with monkeypatch.context() as patch:
        patch.setattr(flow, '_collect_file_index', fail_collection)
        with pytest.raises(RuntimeError, match='interrupted'):
            flow.analyze(ENTRY)
    assert flow._indexed_snapshot is None and flow._global_rebinding_cache is None
    last = flow.analyze(ENTRY)
    assert last.inputs['module_global_rebindings'][0]['name'] == 'flag'
    assert all(b['reason'] != 'source_unavailable' for b in last.boundaries)


def fail_collection(*args):
    raise RuntimeError('interrupted')


def test_policy_change_refreshes_fixed_source(tmp_path, monkeypatch):
    from pcresolve.flow.index import source
    from pcresolve.frontend.source_snapshot import SourceReadPolicy

    (tmp_path / 'main.py').write_text(CODE)
    store = CountingStore()
    flow = FlowAnalyzer(project_root=tmp_path, source_store=store, fixed_snapshot=True)
    flow.analyze(ENTRY)
    monkeypatch.setattr(source, 'FLOW_SOURCE', SourceReadPolicy('utf-8'))
    flow.analyze(ENTRY)
    assert len(store.reads) == 2


## Run interleaved queries with a fresh store and meter the final call.
## 在新的共享存储上交错查询，记录最后一次调用的计量结果。
def _interleaved_query(root, case, cap, fixed):
    store = SourceStore()
    limits = AnalysisLimits(max_work=cap)
    options = {'fixed_snapshot': True} if fixed else {}
    x = FlowAnalyzer(source_files=[root / 'a.py'], import_roots=[root],
                     source_store=store, **options)
    y = FlowAnalyzer(source_files=[root / 'b.py'], import_roots=[root],
                     source_store=store, analysis_limits=limits if case == 'peer' else None)
    entry = FunctionRef('a', 'f')
    first = x.analyze(entry)
    saved = first.to_dict()
    y.analyze(FunctionRef('b', 'f'))
    assert x.analyze(entry).to_dict() == saved
    assert first.to_dict() == saved

    if case == 'peer':
        owner, entry = y, FunctionRef('b', 'g')
    else:
        x.analysis_limits = limits
        owner = x
    try:
        result = owner.analyze(entry)
    except AnalysisLimitExceeded as exc:
        return type(exc), exc.reason, exc.work, None
    return None, None, owner._analysis_budget.work, result.to_dict()


@pytest.mark.parametrize('case', ['peer', 'switch'])
@pytest.mark.parametrize('offset', [None, -1, 0, 1])
def test_shared_snapshot_preserves_work_limits(tmp_path, case, offset):
    code = 'def f(x): return x\n'
    (tmp_path / 'a.py').write_text(code)
    if case == 'peer':
        code += 'def g(x): return f(x)\n'
    (tmp_path / 'b.py').write_text(code)

    unlimited = _interleaved_query(tmp_path, case, None, False)
    assert unlimited[0] is None
    work = unlimited[2]
    cap = None if offset is None else work + offset
    expected = _interleaved_query(tmp_path, case, cap, False)
    if offset == -1:
        assert expected == (AnalysisLimitExceeded, 'work', work, None)
    else:
        assert expected == unlimited
    assert _interleaved_query(tmp_path, case, cap, True) == expected


@pytest.mark.parametrize('change', ['extra', 'replacement', 'policy'])
def test_fixed_snapshot_restores_shared_selection(tmp_path, change):
    path = tmp_path / 'main.py'
    extra = tmp_path / 'extra.py'
    path.write_text(CODE)
    extra.write_text('def extra(): pass\n')
    store = CountingStore()
    flow = FlowAnalyzer(source_files=[path], source_store=store, fixed_snapshot=True)
    first = flow.analyze(ENTRY)
    saved = first.to_dict()
    key = str(path)
    original = flow._indexed_snapshot.documents[key]

    if change == 'extra':
        store.snapshot([key, str(extra)], FLOW_SOURCE)
    elif change == 'replacement':
        store.snapshot([str(extra)], FLOW_SOURCE)
        store.snapshot([key], FLOW_SOURCE)
        assert store._cache[key] is not original
    else:
        store.snapshot([key], OWNERSHIP_SOURCE)
        assert store._cache[key] is original

    store.reads.clear()
    assert flow.analyze(ENTRY).to_dict() == saved
    assert store._cache.keys() == {key}
    assert store._cache[key] is flow._indexed_snapshot.documents[key]
    assert store._cache_policies[key] == FLOW_SOURCE
    flow.expand(first, first.calls[0].id, isolate=True, preserve_lineage=True)
    assert first.to_dict() == saved
    assert store.reads == [key]
