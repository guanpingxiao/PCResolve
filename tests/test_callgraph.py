## @package tests.test_callgraph
#  Source identity, conservative target lookup and independent graph builds.

import ast
from collections import Counter
from pathlib import Path

import pytest

import pcresolve
from pcresolve import AnalysisLimitExceeded, AnalysisLimits, CallGraphAnalyzer
from pcresolve.callgraph import CallGraph, CallTarget
from pcresolve.facts.program_facts import FunctionSignature, bind_ast_call
from pcresolve.frontend.source_snapshot import SourceStore


def _write(root, text, name='main.py'):
    path = root / name
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(text, encoding='utf-8')
    return path


def _graph(root, text):
    _write(root, text)
    return CallGraphAnalyzer(root).build()


def _targets(graph):
    return [[(t.callee.fqn, t.binding) for t in s.targets] for s in graph.callsites]


def test_exact_locations_and_snapshot_identity(tmp_path):
    text = """def h(t):
    return t

def f(x, y):
    a = h(x)
    return h(y)
"""
    path = _write(tmp_path, text)
    analyzer = CallGraphAnalyzer(tmp_path)
    graph = analyzer.build()
    assert isinstance(graph, CallGraph)
    assert [s.span.coordinates for s in graph.callsites] == [(5, 8, 5, 12), (6, 11, 6, 15)]
    assert [t.callee.qualname for s, t in graph.iter_edges()] == ['h', 'h']
    with pytest.raises(TypeError):
        graph.source_hashes['main.py'] = ''
    path.write_text(text.replace('h(x)', 'h(z)'), encoding='utf-8')
    updated = analyzer.build()
    assert graph.callsites == updated.callsites
    assert graph.source_hashes != updated.source_hashes
    path.write_text('def g(): pass', encoding='utf-8')
    assert analyzer.build().callsites == ()


def test_full_call_round_trip_with_utf8_and_dynamic_arguments(tmp_path):
    source = """def f(o, args, kw):
    中文 = h(1), h(2), factory()()
    o.run(*args, **kw)
    h(
        other(x())
    )
"""
    graph = _graph(tmp_path, source)
    nodes = [n for n in ast.walk(ast.parse(source)) if isinstance(n, ast.Call)]
    assert len(graph.callsites) == len(nodes) == 8
    assert len({s.span.coordinates[:2] for s in graph.callsites}) == 7
    recovered = []
    for site in graph.callsites:
        assert site.caller.fqn == 'main.f'
        node, = [n for n in nodes if pcresolve.SourceSpan.from_ast('main.py', n) == site.span]
        recovered.append(ast.get_source_segment(source, node))
        if isinstance(node.func, ast.Attribute):
            assert node.func.value.id == 'o' and isinstance(node.args[0], ast.Starred)
            assert node.keywords[0].arg is None
    assert recovered == ['h(1)', 'h(2)', 'factory()', 'factory()()', 'o.run(*args, **kw)',
                         'h(\n        other(x())\n    )', 'other(x())', 'x()']


def test_receiver_binding_and_consumption(tmp_path):
    source = """class C:
    def h(self, t): pass
    @staticmethod
    def s(self): self.h(x)
    @classmethod
    def c(cls): cls.c()
    @custom
    def d(self): pass
    def f(obj): obj.h(x), C.h(obj, x), obj.s(), C.c(), obj.d()
    def g(self):
        self = other
        self.h(x)
    def a(self): h(x), C(), super().h(x)
"""
    graph = _graph(tmp_path, source)
    assert _targets(graph) == [
        [], [('main.C.c', 'class')], [('main.C.h', 'instance')], [('main.C.h', 'none')],
        [('main.C.s', 'none')], [('main.C.c', 'class')], [('main.C.d', 'unknown')],
        [], [], [], [], [],
    ]
    site = graph.callsites[2]
    assert site.reason == 'lexical_receiver'
    args = ast.parse(source).body[0].body[0].args
    call = ast.parse('obj.h(x)', mode='eval').body
    raw = FunctionSignature.from_ast(args, args.args)
    assert bind_ast_call(call, raw)[0][0]['parameter'] == 'self'
    offset = int(site.targets[0].binding == 'instance')
    bound = FunctionSignature.from_ast(args, args.args[offset:])
    assert bind_ast_call(call, bound)[0][0]['parameter'] == 't'


def test_candidate_specific_binding_and_conflicts(tmp_path):
    from pcresolve.callgraph.resolve import merge_targets

    graph = _graph(tmp_path, """class C:
    if flag:
        def h(self): pass
    else:
        @classmethod
        def h(cls): pass
    def run(self): self.h()
""")
    site, = graph.callsites
    assert (site.status, site.reason) == ('candidate', 'multiple_targets')
    assert _targets(graph) == [[('main.C.h', 'instance'), ('main.C.h', 'class')]]
    first, second = site.targets
    assert list(graph.iter_edges()) == [(site, first), (site, second)]
    assert merge_targets([first, first, CallTarget(first.callee, 'none')]) == (
        CallTarget(first.callee, 'unknown'),)


def test_lexical_scope_and_excluded_sources(tmp_path):
    graph = _graph(tmp_path, """h()
def h(): pass
@h()
async def f(a=h()) -> h():
    class C:
        h()
        def m(self): h()
    x: h() = lambda: h()
    def inner(): h()
    def h(): pass
    inner()
    [h() for h in h()]
    h()
def outer(h):
    def inner(): h()
def g():
    h()
    h = unknown
""")
    assert [s.caller.qualname for s in graph.callsites] == [
        'f.C.m', 'f.inner', 'f', 'f', 'f', 'f', 'outer.inner', 'g']
    assert [s.targets[0].callee.qualname if s.targets else None for s in graph.callsites] == [
        'f.h', 'f.h', 'f.inner', None, 'f.h', 'f.h', None, None]
    assert len(graph.definitions) == 8


def test_import_aliases_and_cycles(tmp_path):
    _write(tmp_path, 'def h(): pass\nclass C:\n    def m(self): pass', 'src/p/lib.py')
    _write(tmp_path, 'from .lib import h as a, C\nfrom .main import loop', 'src/p/api.py')
    _write(tmp_path, """from .api import a as b, loop, C
import p.lib as lib
def f():
    from .lib import h as k
    k(), b(), lib.h(), C.m(x), loop()
def g(): k()
def conflict():
    from .lib import h
    from somewhere import h
    h()
""", 'src/p/main.py')
    graph = CallGraphAnalyzer(tmp_path, import_roots=['src']).build()
    assert _targets(graph) == [[('p.lib.h', 'none')]] * 3 + [[('p.lib.C.m', 'none')]] + [[]] * 3
    assert graph.callsites[4].reason == 'alias_cycle'


def test_file_selection_and_module_conflicts(tmp_path):
    a = _write(tmp_path, 'def h(): pass\ndef f(): h()', 'a/lib.py')
    b = _write(tmp_path, 'def h(): pass', 'b/lib.py')
    c = _write(tmp_path, 'from lib import h\ndef g(): h()', 'b/main.py')
    roots = ['a', 'b']
    graph = CallGraphAnalyzer(tmp_path, source_files=[b, c, a, a], import_roots=roots).build()
    assert graph == CallGraphAnalyzer(tmp_path, import_roots=roots).build()
    assert len(graph.definitions) == 4
    assert [s.status for s in graph.callsites] == ['resolved', 'candidate']
    assert {d.file_path for d in graph.diagnostics} == {'a/lib.py', 'b/lib.py'}
    assert not CallGraphAnalyzer(tmp_path, source_files=[]).build().definitions
    for kwargs in [dict(source_files=['../outside.py']), dict(import_roots=['a'])]:
        with pytest.raises(ValueError):
            CallGraphAnalyzer(tmp_path, **kwargs).build()
    with pytest.raises(ValueError):
        CallGraphAnalyzer(tmp_path / 'missing').build()


def test_diagnostics_and_limits(tmp_path):
    _write(tmp_path, 'def invalid(', '__init__.py')
    _write(tmp_path, 'def f(): f()')
    files = ['main.py', '__init__.py', 'missing.py']
    graph = CallGraphAnalyzer(tmp_path, source_files=files).build()
    assert [(d.file_path, d.stage) for d in graph.diagnostics] == [
        ('__init__.py', 'parse'), ('missing.py', 'read')]
    assert list(graph.source_hashes) == ['main.py']
    assert len(graph.callsites) == 1
    with pytest.raises(AnalysisLimitExceeded):
        CallGraphAnalyzer(tmp_path, limits=AnalysisLimits(max_work=2)).build()


def test_linear_collection_without_entry_analysis(tmp_path, monkeypatch):
    def forbidden(*args, **kwargs):
        pytest.fail('unexpected entry analysis')

    for cls, name in [(pcresolve.FlowAnalyzer, 'analyze'), (pcresolve.FlowAnalyzer, 'expand'),
                      (pcresolve.ProjectAnalyzer, 'analyze')]:
        monkeypatch.setattr(cls, name, forbidden)
    counts = Counter()
    read, parse = SourceStore.read_document, ast.parse

    def read_once(self, path, *args):
        counts[Path(path).name] += 1
        return read(self, path, *args)

    def parse_once(*args, **kwargs):
        counts['parse'] += 1
        return parse(*args, **kwargs)

    monkeypatch.setattr(SourceStore, 'read_document', read_once)
    monkeypatch.setattr(ast, 'parse', parse_once)
    source = 'def a0(): b0()\ndef b0(): a0(), b0()\n'
    for i in range(1, 100):
        for name in 'ab':
            source += f'def {name}{i}(): a{i-1}(), b{i-1}()\n'
    graph = _graph(tmp_path, source)
    assert counts == {'main.py': 1, 'parse': 1}
    assert len(graph.callsites) == len(list(graph.iter_edges())) == 399


def test_collect_each_tree_before_reading_the_next(tmp_path, monkeypatch):
    from pcresolve.callgraph.collect import Collection

    events = []
    read, parse, collect = SourceStore.read_document, ast.parse, Collection.collect

    def track_read(self, path, *args):
        events.append(('read', Path(path).name))
        return read(self, path, *args)

    def track_parse(*args, **kwargs):
        events.append(('parse', events[-1][1]))
        return parse(*args, **kwargs)

    def track_collect(self, tree, entry, path, budget):
        events.append(('collect', path))
        return collect(self, tree, entry, path, budget)

    monkeypatch.setattr(SourceStore, 'read_document', track_read)
    monkeypatch.setattr(ast, 'parse', track_parse)
    monkeypatch.setattr(Collection, 'collect', track_collect)
    for name in ('first', 'second'):
        _write(tmp_path, f"""from workers import {name.title()} as Worker
def run(flag):
    if flag:
        w = Worker()
        w.run()
    else:
        w.run()
""", name + '.py')
    _write(tmp_path, """class First:
    def run(self): pass
class Second:
    def run(self): pass
""", 'workers.py')
    graph = CallGraphAnalyzer(tmp_path).build()
    assert events == [(step, path) for path in ('first.py', 'second.py', 'workers.py')
                      for step in ('read', 'parse', 'collect')]
    assert _targets(graph) == [
        [], [('workers.First.run', 'instance')], [],
        [], [('workers.Second.run', 'instance')], []]


def test_late_cross_module_bases_and_overrides(tmp_path):
    _write(tmp_path, """from middle import B as Base
class C(Base):
    def __init__(self): super().__init__()
    def m(self): pass
def api(): C()
""", 'child.py')
    _write(tmp_path, """from parent import A
class B(A):
    def __new__(cls): return super().__new__(cls)
    def run(self): self.m()
""", 'middle.py')
    _write(tmp_path, """class A:
    def __new__(cls): pass
    def __init__(self): pass
    def m(self): pass
""", 'parent.py')
    graph = CallGraphAnalyzer(tmp_path).build()
    assert _targets(graph) == [
        [], [('parent.A.__init__', 'instance')],
        [('middle.B.__new__', 'class'), ('child.C.__init__', 'instance')],
        [], [('parent.A.__new__', 'none')], [('parent.A.m', 'instance')]]
    assert [s.status for s in graph.callsites] == [
        'unresolved', 'resolved', 'resolved', 'unresolved', 'resolved', 'candidate']
    assert graph.callsites[-1].reason == 'known_override'


def test_unstable_descriptors_and_mixed_exports(tmp_path):
    _write(tmp_path, """if flag:
    def mixed(): pass
else:
    class mixed: pass
""", 'lib.py')
    graph = _graph(tmp_path, """from lib import mixed
def staticmethod(func): return func
class C:
    @staticmethod
    def m(self): pass
    def f(self): self.m(), mixed()
""")
    assert _targets(graph) == [[('main.C.m', 'unknown')], []]


def test_imported_module_with_wildcard_parent(tmp_path):
    _write(tmp_path, 'from .other import *', 'p/__init__.py')
    _write(tmp_path, 'def h(): pass', 'p/lib.py')
    graph = _graph(tmp_path, 'import p.lib as m\ndef f(): m.h()')
    assert _targets(graph) == [[('p.lib.h', 'none')]]


def test_parser_recursion_and_declared_encoding(tmp_path, monkeypatch):
    original = ast.parse

    def parse(text, *args, **kwargs):
        if text == '# too deep':
            raise RecursionError('parser recursion')
        return original(text, *args, **kwargs)

    monkeypatch.setattr(ast, 'parse', parse)
    _write(tmp_path, '# too deep', 'deep.py')
    (tmp_path / 'ok.py').write_bytes(b'# coding: latin-1\ndef f(): f("\xe9")')
    graph = CallGraphAnalyzer(tmp_path).build()
    assert _targets(graph) == [[('ok.f', 'none')]]
    error, = graph.diagnostics
    assert (error.file_path, error.stage) == ('deep.py', 'parse')


def test_scan_failure_and_legacy_keyword_coordinates(tmp_path, monkeypatch):
    import os

    original = os.scandir
    (tmp_path / 'bad').mkdir()

    def scan(path):
        if path == tmp_path / 'bad':
            raise PermissionError('inaccessible')
        return original(path)

    monkeypatch.setattr(os, 'scandir', scan)
    source = 'def f(o): 中文 = o.async()'
    graph = _graph(tmp_path, source)
    assert graph.diagnostics[0].stage == 'scan'
    site, = graph.callsites
    assert ast.get_source_segment(source, site.span) == 'o.async()'


def test_repeated_bodies_do_not_share_nested_definitions(tmp_path):
    graph = _graph(tmp_path, """def f():
    def inner(): pass
    inner()
def f():
    def inner(): pass
    inner()
def run(): f()
""")
    assert [[t.callee.span.lineno for t in s.targets] for s in graph.callsites] == [
        [2], [5], [1, 4]]


def test_failed_duplicate_module_and_missing_span(tmp_path, monkeypatch):
    original = ast.parse

    def parse(*args, **kwargs):
        tree = original(*args, **kwargs)
        for node in ast.walk(tree):
            if isinstance(node, ast.Call):
                node.end_col_offset = None
        return tree

    monkeypatch.setattr(ast, 'parse', parse)
    _write(tmp_path, 'def h(): pass', 'a/lib.py')
    _write(tmp_path, 'def bad(', 'b/lib.py')
    _write(tmp_path, 'from lib import h\ndef f(): h()', 'a/use.py')
    graph = CallGraphAnalyzer(tmp_path, import_roots=['a', 'b']).build()
    site, = graph.callsites
    assert site.span.end_col_offset is None
    assert site.status == 'unresolved'
    assert {d.stage for d in graph.diagnostics} == {'parse', 'module_conflict', 'span'}


def test_method_reassignment_and_comprehension_targets(tmp_path):
    graph = _graph(tmp_path, """class C:
    def f(self): self.h = other; self.h()
    def h(self): pass
def h(): pass
def use(values): [h() for h in values], h()
""")
    assert _targets(graph) == [[], [], [('main.h', 'none')]]


def test_direct_definition_after_wildcard_restores_binding(tmp_path):
    _write(tmp_path, """def before(): pass
from somewhere import *
def after(): pass
def use(): before(), after()
""", 'lib.py')
    graph = _graph(tmp_path, 'from lib import before, after\ndef run(): before(), after()')
    assert _targets(graph) == [[], [('lib.after', 'none')]] * 2


def test_property_returns_and_implicit_special_descriptors(tmp_path):
    graph = _graph(tmp_path, """class C:
    @property
    def factory(self): return C
    def __new__(cls): cls.f()
    def __init_subclass__(cls): pass
    def f(self):
        self.factory(), self.__new__(C), C.__init_subclass__()
""")
    assert _targets(graph) == [
        [], [], [('main.C.__new__', 'none')], [('main.C.__init_subclass__', 'class')]]
    assert graph.callsites[1].reason == 'dynamic_receiver'
