## @package tests.test_flow_fixed_snapshot
#  Verify opt-in primary source reuse without sharing query state.
#
#
#  Cover freshness, failure recovery and isolation of shared source stores.
#  覆盖源码刷新、构建失败恢复与共享源码存储的隔离。


import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.frontend.source_snapshot import SourceStore
from pcresolve.runtime.limits import AnalysisLimits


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
