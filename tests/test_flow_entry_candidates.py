## @package tests.test_flow_entry_candidates
#  Preserve ordered entry selection, including ambiguous names and fallback paths.
#
#
#  Compare qualified lookup with the original selector on small source sets.
#  在小型源码集合上对照原有选择器与限定名查询。


import pytest

from pcresolve import FlowAnalyzer, FunctionRef
from pcresolve.flow.model.results import _matches
from pcresolve.flow.runtime import analysis_run


@pytest.fixture
def flow(tmp_path):
    (tmp_path / 'first.py').write_text(
        'def f(x): return x\n'
        'def dup(x): return x\n'
        'def dup(y): return y\n'
        'class Base:\n'
        '    def __init__(self, x): self.x = x\n'
        '    def method(self, x): return x\n'
        'class Child(Base): pass\n'
        'def outer(x):\n'
        '    def inner(y): return y\n'
        '    return inner(x)\n'
    )
    (tmp_path / 'second.py').write_text('from first import f as imported\ndef f(x): return x\n')
    (tmp_path / 'plain.py').write_text('def f(x): return x\nalias = f\n')
    return FlowAnalyzer(project_root=tmp_path)


def test_location_and_ambiguity_match_original_scan(flow, tmp_path):
    flow._index()
    for entry in (
        FunctionRef('first', 'dup'),
        FunctionRef('first', 'dup', lineno=2),
        FunctionRef('first', 'dup', str(tmp_path / 'first.py'), 3),
        FunctionRef('first', 'dup', str(tmp_path / 'second.py'), 2),
        FunctionRef('second', 'f'),
        FunctionRef('first', 'outer.inner'),
        FunctionRef('first', 'Base.method'),
        FunctionRef('first', 'missing'),
        FunctionRef('', 'f'),
        FunctionRef('', 'outer'),
    ):
        original = [(r, n) for r, n in flow.definitions if _matches(r, entry)]
        if entry.module:
            candidates = flow._definition_index.find(entry.module, entry.qualname)
            assert [(r, n) for r, n in candidates if _matches(r, entry)] == original
        if len(original) == 1:
            assert flow.analyze(entry).entry == original[0][0]
        else:
            with pytest.raises(ValueError, match='exactly one'):
                flow.analyze(entry)


def test_fallbacks_and_unhashable_selector(flow):
    for module, name, expected in (
        ('first', 'Base', 'Base.__init__'),
        ('first', 'Child.method', 'Base.method'),
        ('plain', 'alias', 'f'),
        ('second', 'imported', 'f'),
    ):
        assert flow.analyze(FunctionRef(module, name)).entry.qualname == expected
    assert flow.analyze(FunctionRef([], 'outer')).entry.qualname == 'outer'


def test_qualified_match_only_filters_the_requested_bucket(flow, monkeypatch):
    seen = []
    monkeypatch.setattr(analysis_run, '_matches', lambda r, e: seen.append(r) or _matches(r, e))
    flow.analyze(FunctionRef('first', 'dup', lineno=3))
    assert [(r.module, r.qualname, r.lineno) for r in seen] == [
        ('first', 'dup', 2), ('first', 'dup', 3)]
