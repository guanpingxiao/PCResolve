## @package tests.test_flow_3d_references
#  Check generation-local reference records against the metered direct traversal.
#  以逐节点计量路径为对照，验证同代引用记录及各入口独立的绑定证明。


import ast
from unittest.mock import patch

import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.proofs.callables import _callable_instance_binding as inst
from pcresolve.frontend.source_snapshot import SourceStore
from pcresolve.runtime.limits import AnalysisLimits


PROVIDER = (
    'class V:\n'
    '    def __init__(self, cfg): self.cfg = cfg\n'
    '    def __call__(self, data): return self.cfg\n'
    'a = {"key": 1}\n'
    'b = {"other": 2}\n'
    'x = V(a)\n'
    'y: V = V(cfg=b)\n'
)
CLIENT = (
    'import provider as p\n'
    'def idle(d): return d\n'
    'def first(d): return p.x(d)\n'
    'def second(d): return p.y(d)\n'
    'def both(d): return p.x(d), p.y(d)\n'
)
MODES = [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True}]


def project(root, provider=PROVIDER, **options):
    (root / 'provider.py').write_text(provider)
    (root / 'client.py').write_text(CLIENT)
    return FlowAnalyzer(project_root=root, **options)


def query(analyzer, entry='first'):
    return analyzer.analyze(FunctionRef('client', entry), max_depth=2)


def binding(result):
    return result.calls[0].callable_instance_evidence['binding']


@pytest.mark.parametrize('options', MODES)
@pytest.mark.parametrize('reverse', [False, True])
def test_share_records_across_distinct_instances(tmp_path, options, reverse):
    a = project(tmp_path, **options)
    order = ['first', 'second', 'both']
    if reverse:
        order.reverse()
    with patch.object(inst, '_reference_scan', wraps=inst._reference_scan) as scan:
        query(a, 'idle')
        assert scan.call_count == 0 and a._instance_references is None
        for name in order * 2:
            r = query(a, name)
            assert binding(r)['status'] == 'source_bound'
            binding(r)['receiver_state'].clear()
            assert scan.call_count == 1
        assert binding(query(a))['receiver_state']['cfg']['items']['key']['value'] == 1
        assert scan.call_count == 1
    table = a._instance_references
    assert not table.truncated
    indexed = {id(n) for bodies in a.module_bodies.values() for _, body in bodies
               for statement in body for n in ast.walk(statement)}
    for key in ('provider.x', 'provider.y', 'provider.a', 'provider.b', 'provider'):
        records = table.records[key]
        assert records and all(id(item[3]) in indexed for item in records)
        assert [r[0] for r in records] == sorted(r[0] for r in records)


def test_literal_packs_early_uses_and_issue_order(tmp_path):
    (tmp_path / 'aaa.py').write_text(
        'import provider as m\nfrom provider import x as ref\n'
        'def early(): return consume(m, ref, m.a(), m.x.other)\n')
    (tmp_path / 'other.py').write_text(PROVIDER + 'sink(y)\n')
    a = project(tmp_path, PROVIDER + (
        'c = d = V(*(left,))\ne = V(*[right])\nf = V(**{"cfg": extra})\n'
        'g = V(x)\nh = V(a)\n'))
    direct = FlowAnalyzer(project_root=tmp_path, analysis_limits=AnalysisLimits())
    for entry in ['second', 'first', 'both', 'first']:
        result = query(a, entry)
        assert result.to_dict() == query(direct, entry).to_dict()
        if entry == 'first':
            reasons = [i['reason'] for i in binding(result)['issues']]
            assert 'callable_instance_module_alias_or_escape' in reasons
            assert 'callable_instance_visible_write_or_escape' in reasons
    keys = a._instance_references.records.keys()
    assert {'provider.' + k for k in 'c d e f g h left right extra'.split()} <= keys
    assert 'other.y' in keys and 'provider.y' in keys


@pytest.mark.parametrize('options', MODES)
def test_explicit_meter_bypasses_even_warm_tables(tmp_path, options):
    a = project(tmp_path, **options)
    original = query(a).to_dict()
    assert a._instance_references is not None
    a.analysis_limits = AnalysisLimits(max_work=None)
    with patch.object(inst, '_project', side_effect=AssertionError):
        assert query(a).to_dict() == original
        k = a._analysis_budget.work
        assert a._instance_references is None
        a.analysis_limits = AnalysisLimits(max_work=k)
        assert query(a).to_dict() == original
        assert a._analysis_budget.work == k and a._instance_references is None
    a.analysis_limits = None
    assert query(a).to_dict() == original
    assert a._instance_references is not None


def test_missing_key_runs_directly_without_publishing(tmp_path, monkeypatch):
    (tmp_path / 'aaa.py').write_text('from provider import a\nsink(a)\n')
    a = project(tmp_path)
    keys = inst._candidate_keys
    monkeypatch.setattr(inst, '_candidate_keys', lambda obj: keys(obj) - {'provider.a'})
    with patch.object(inst, '_direct', wraps=inst._direct) as direct:
        assert binding(query(a))['status'] == 'unconfirmed'
        assert direct.call_count == 1 and a._instance_references is None
        assert binding(query(a, 'second'))['status'] == 'source_bound'
        assert 'provider.a' not in a._instance_references.records
        assert binding(query(a))['status'] == 'unconfirmed'
        assert direct.call_count == 2


def test_empty_records_and_truncated_prefix_are_distinct(tmp_path, monkeypatch):
    (tmp_path / 'unused.py').write_text(PROVIDER)
    a = project(tmp_path)
    monkeypatch.setattr(inst, 'NODE_LIMIT', 0)
    for entry in ['first', 'second']:
        value = binding(query(a, entry))
        assert value['status'] == 'unconfirmed'
        assert value['issues'][-1]['reason'] == 'callable_instance_binding_budget'
        assert a._instance_references.truncated
        assert not any(a._instance_references.records.values())
    monkeypatch.setattr(inst, 'NODE_LIMIT', 1000)
    assert binding(query(a))['status'] == 'source_bound'
    assert not a._instance_references.truncated
    assert not a._instance_references.records['unused']


def test_unrenderable_approved_annotation_retries_directly(tmp_path, monkeypatch):
    provider = PROVIDER.replace('x = V(a)', 'x: make().Type = V(a)')
    a = project(tmp_path, provider)
    original = inst.syntax_facts.binding_name

    def fail(node):
        if isinstance(node, ast.Attribute) and node.attr == 'Type':
            return None
        return original(node)

    monkeypatch.setattr(inst.syntax_facts, 'binding_name', fail)
    with patch.object(inst, '_direct', wraps=inst._direct) as direct:
        assert binding(query(a))['status'] == 'source_bound'
        assert direct.call_count == 1 and a._instance_references is None
    monkeypatch.setattr(inst.syntax_facts, 'binding_name', original)
    assert binding(query(a))['status'] == 'source_bound'
    assert a._instance_references is not None


def test_interruption_and_reentry_cannot_publish_partial_table(tmp_path, monkeypatch):
    a = project(tmp_path)
    scan = inst._reference_scan

    def interrupt(*args, **kwargs):
        scan(*args, **kwargs)
        raise MemoryError

    monkeypatch.setattr(inst, '_reference_scan', interrupt)
    with pytest.raises(MemoryError):
        query(a)
    assert a._instance_references is None and not a._instance_references_building
    monkeypatch.setattr(inst, '_reference_scan', scan)
    a._instance_references_building = True
    assert binding(query(a))['status'] == 'source_bound'
    assert a._instance_references is None
    a._instance_references_building = False
    assert binding(query(a))['status'] == 'source_bound'
    assert a._instance_references is not None


@pytest.mark.parametrize('options', MODES)
def test_shared_store_and_changed_selection(tmp_path, options):
    store = SourceStore()
    a = project(tmp_path, source_store=store, **options)
    before = query(a).to_dict()
    old = a._instance_references
    other = tmp_path / 'extra.py'
    other.write_text('from provider import x\ndef f(): return x\n')
    peer = FlowAnalyzer(source_files=[other], source_store=store)
    peer.analyze(FunctionRef('extra', 'f'))
    assert query(a).to_dict() == before
    assert peer._instance_references is None
    a.add_files([other])
    assert binding(query(a))['status'] == 'unconfirmed'
    assert old is not a._instance_references


def test_same_path_change_and_failed_reindex(tmp_path):
    a = project(tmp_path)
    assert binding(query(a))['status'] == 'source_bound'
    old = a._instance_references
    (tmp_path / 'client.py').write_text(CLIENT + 'sink(p.x)\n')
    with patch.object(a, '_collect_file_index', side_effect=ArithmeticError):
        with pytest.raises(ArithmeticError):
            query(a)
    assert a._indexed_snapshot is None and a._instance_references is None
    assert binding(query(a))['status'] == 'unconfirmed'
    assert a._instance_references is not old
