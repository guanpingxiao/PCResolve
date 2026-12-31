## @package tests.test_flow_class_scan_escape
#  Verify replay of completed escape scans and real traversal of sensitive files.
#  验证完整文件的逃逸扫描重放以及敏感文件的实际重算。


import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.index import definitions
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimits
from tests.test_value_flow_callable_instance_binding import CONSUMER, PROVIDER, call


class EscapeLog(FlowAnalyzer):
    def _resolve_class(self, caller, name):
        if name == 'probe':
            self.visits.append(caller.module)
        return super()._resolve_class(caller, name)


def make_flow(root, *sources, **options):
    for module, source in zip('abcd', sources):
        (root / (module + '.py')).write_text('sink(probe)\n' + source)
    return EscapeLog(project_root=root, **options)


def scan(flow, callback=None, sentinel=None):
    flow._index()
    flow.visits = []
    flow._class_type_test_namespace = sentinel
    return flow._class_binding_writes(include_escapes=True, private_result=callback)


@pytest.mark.parametrize('options', [{}, {'fixed_snapshot': False}, {'fixed_snapshot': True}])
def test_file_replay_preserves_evidence_and_invalidates_the_generation(tmp_path, options):
    flow = make_flow(tmp_path, 'class T: pass\nsink(T, T, key=T)\n', '', **options)
    records, cut = scan(flow)
    assert not cut and len(records) == 3
    assert flow.visits == ['a', 'b']
    expected = records[:]
    records.clear()
    replay, cut = scan(flow)
    assert not cut and replay == expected and not flow.visits
    assert replay[0][-1] is replay[1][-1] is expected[0][-1]
    flow._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=None))
    assert scan(flow) == (expected, False)
    assert flow.visits == ['a', 'b']
    flow._analysis_budget = None
    extra = tmp_path / 'extra.py'
    extra.write_text('sink(probe)\n')
    flow.add_files([extra])
    scan(flow)
    assert flow.visits == ['a', 'b', 'extra']
    scan(flow)
    assert not flow.visits


def test_cut_file_retries_and_exact_cost_replays(tmp_path, monkeypatch):
    # Costs are 6, 18 and 6, including exposed arguments. The limit is shared.
    flow = make_flow(tmp_path, '', 'class T: pass\nsink(probe, T, T)\n', '')
    monkeypatch.setattr(definitions, '_CLASS_BINDING_NODE_LIMIT', 19)
    first, cut = scan(flow)
    assert cut and len(first) == 1
    monkeypatch.setattr(definitions, '_CLASS_BINDING_NODE_LIMIT', 30)
    full, cut = scan(flow)
    assert not cut and len(full) == 2 and first == full[:1]
    assert flow.visits == ['b', 'b', 'c']
    for limit, visits, count in [(19, ['b', 'b'], 1), (23, ['b', 'b'], 2),
                                 (24, [], 2), (25, [], 2), (30, [], 2)]:
        monkeypatch.setattr(definitions, '_CLASS_BINDING_NODE_LIMIT', limit)
        assert scan(flow) == (full[:count], limit < 30)
        assert flow.visits == visits


def test_projection_and_failed_scan_do_not_publish_files(tmp_path, monkeypatch):
    flow = make_flow(tmp_path, '', 'class T: pass\nsink(T().method())\n')
    events = []

    def private(ref, node, owners):
        events.append((ref, node, owners))
        return True

    scan(flow, private)
    assert events and flow.visits == ['a', 'b']
    original = flow._resolve_class

    def stop(ref, name):
        if name == 'probe' and ref.module == 'b':
            raise RuntimeError('aborted')
        return original(ref, name)

    with monkeypatch.context() as patch:
        patch.setattr(flow, '_resolve_class', stop)
        with pytest.raises(RuntimeError, match='aborted'):
            scan(flow)
    assert not flow._class_binding_escape_scan
    assert flow.visits == ['a']
    scan(flow)
    assert flow.visits == ['a', 'b']
    scan(flow)
    assert not flow.visits
    scan(flow, private)
    assert flow.visits == ['a', 'b'] and events[0] == events[1]


@pytest.mark.parametrize('field', ['__name__', '__doc__', '__qualname__', '__module__'])
def test_metadata_with_no_resolved_owner_still_recomputes(tmp_path, field):
    flow = make_flow(tmp_path, '', f'sink(Other.f.{field})\n', '')
    assert scan(flow) == ([], False)
    assert scan(flow) == ([], False)
    assert flow.visits == ['b']


@pytest.mark.parametrize('stable', [False, True])
def test_type_proofs_and_namespace_guard(tmp_path, stable):
    source = 'class T: pass\ndef f(x): return isinstance(x, T)\n'
    inner = 'from a import T\ndef g(x): return sink(issubclass(x, T))\n'
    flow = make_flow(tmp_path, source, inner, '' if stable else 'import builtins\n')
    expected = scan(flow)
    assert flow._class_type_test_namespace is stable
    assert scan(flow) == expected
    assert flow._class_type_test_namespace is stable
    assert flow.visits == (['a', 'b'] if stable else ['a'])
    # An initial False can be the recursion guard, not a completed premise.
    scan(flow, sentinel=False)
    assert flow.visits == ['a', 'b']


@pytest.mark.parametrize('repetitions, steps, expected', [
    (1, 1, ('unconfirmed', 'unconfirmed')),
    (1, 5, ('source_bound', 'unconfirmed')),
    (1, 8, ('source_bound', 'unconfirmed')),
    (1, 8000, ('source_bound', 'source_bound')),
    (1600, 8000, ('source_bound', 'unconfirmed')),
])
def test_metadata_proofs_use_the_current_entry_budget(tmp_path, repetitions, steps, expected):
    provider = PROVIDER + '\ndef audit(sink):\n' + (
        '    sink(Validator.__call__.__name__)\n' * repetitions)
    consumer = ('class D: pass\ndef effect(cls):\n    cls.x = 1\n' + CONSUMER
                + CONSUMER.replace('entry', 'alt').replace(
                    '    return', '    effect(D)\n    return'))
    (tmp_path / 'provider.py').write_text(provider)
    (tmp_path / 'consumer.py').write_text(consumer)
    (tmp_path / 'facts.py').write_text('class T: pass\ndef reveal(): return T\n')
    flow = FlowAnalyzer(project_root=tmp_path)
    for i in (0, 1, 0):
        entry = FunctionRef('consumer', ('entry', 'alt')[i])
        result = flow.analyze(entry, max_depth=2, max_class_effect_steps=steps)
        assert call(result).callable_instance_evidence['binding']['status'] == expected[i]
        if repetitions == 1600:
            assert flow._class_effect_fact_steps == (0, -2)[i]
