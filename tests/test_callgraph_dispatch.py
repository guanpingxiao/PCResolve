## @package tests.test_callgraph_dispatch
#  Static dispatch, construction and local receivers.

import pytest

from pcresolve import CallGraphAnalyzer


def _build(root, text):
    (root / 'api.py').write_text(text, encoding='utf-8')
    return CallGraphAnalyzer(root).build()


def _edges(graph):
    return [[(t.callee.fqn, t.binding) for t in s.targets] for s in graph.callsites]


@pytest.mark.parametrize('codec', ['base64', 'rot13'])
def test_codec_error_isolated_at_read(tmp_path, codec):
    (tmp_path / 'bad.py').write_bytes(f'# coding: {codec}\n'.encode())
    graph = _build(tmp_path, 'def healthy(): healthy()')
    assert [(d.file_path, d.stage) for d in graph.diagnostics] == [('bad.py', 'read')]
    assert list(graph.source_hashes) == ['api.py']
    assert _edges(graph) == [[('api.healthy', 'none')]]


def test_rebound_in_defining_module(tmp_path):
    (tmp_path / 'lib.py').write_text("""class C:
    def m(self): pass
    def f(self): self.m()
def other(self): pass
C.m = other
""", encoding='utf-8')
    graph = _build(tmp_path, 'from lib import C as Alias\ndef f(x): Alias.m(x)')
    assert _edges(graph) == [[], []]
    assert all(s.reason == 'shadowed' for s in graph.callsites)


def test_c3_diamond_dispatch_and_descriptor_binding(tmp_path):
    graph = _build(tmp_path, """class A:
    def m(self): pass
    @classmethod
    def c(cls): pass
    @staticmethod
    def s(): pass
class B(A): pass
class C(A):
    def m(self): pass
class D(B, C):
    def f(self): self.m(), self.s(), self.c()
    @classmethod
    def g(cls): cls.m(obj), cls.c()
class E(A):
    def m(self): pass
class L(E, C): pass
class R(C, E): pass
def use(obj): D.m(obj), L.m(obj), R.m(obj)
""")
    assert _edges(graph) == [
        [('api.C.m', 'instance')], [('api.A.s', 'none')], [('api.A.c', 'class')],
        [('api.C.m', 'none')], [('api.A.c', 'class')], [('api.C.m', 'none')],
        [('api.E.m', 'none')], [('api.C.m', 'none')]]
    assert all(s.status == 'resolved' for s in graph.callsites)


def test_only_lexical_target_survives_known_override(tmp_path):
    graph = _build(tmp_path, """class A:
    def m(self): pass
class B(A):
    def f(self): self.m(), A.m(self), B.m(self)
class C(B): pass
class D(C):
    def m(self): pass
""")
    assert _edges(graph) == [[('api.A.m', k)] for k in ('instance', 'none', 'none')]
    assert [s.status for s in graph.callsites] == ['candidate', 'resolved', 'resolved']
    assert graph.callsites[0].reason == 'known_override'


def test_super_requires_intact_method_context(tmp_path):
    graph = _build(tmp_path, """class A:
    def m(self): pass
    @classmethod
    def c(cls): pass
class B(A):
    def m(self): super().m()
    @classmethod
    def c(cls): super().c()
    def explicit(self): super(B, self).m()
    def masked(self, super): super().m()
    def rebound(self): self = other; super().m()
    def outer(self):
        def inner(): super().m()
    @staticmethod
    def static(): super().m()
""")
    assert _edges(graph) == [
        [], [('api.A.m', 'instance')], [], [('api.A.c', 'class')]] + [[]] * 10


def test_allocator_super_preserves_explicit_and_implicit_binding(tmp_path):
    graph = _build(tmp_path, """class A:
    def __new__(cls): return object.__new__(cls)
class B(A):
    def __new__(subtype, /): return super().__new__(subtype)
def api(): B(), B.__new__(B)
""")
    assert _edges(graph) == [
        [], [], [('api.A.__new__', 'none')], [('api.B.__new__', 'class')],
        [('api.B.__new__', 'none')]]
    assert [s.status for s in graph.callsites] == ['unresolved'] * 2 + ['resolved'] * 3
    assert graph.callsites[2].caller.qualname == 'B.__new__'


def test_allocator_super_requires_a_trusted_positional_argument(tmp_path):
    graph = _build(tmp_path, """class A:
    def __new__(cls): pass
class Missing(A):
    def __new__(): super().__new__(A)
class Rebound(A):
    def __new__(cls): cls = other; super().__new__(cls)
class Masked(A):
    def __new__(cls, super): super().__new__(cls)
class Wrapped(A):
    @wrapper
    def __new__(cls): super().__new__(cls)
class Explicit(A):
    def __new__(cls): super(Explicit, cls).__new__(cls)
""")
    assert _edges(graph) == [[]] * 10


@pytest.mark.parametrize('bases, super_status', [
    ('B, C', 'candidate'), ('C, B', 'resolved'),
])
def test_mixed_mro_tracks_receiver_and_super_separately(tmp_path, bases, super_status):
    graph = _build(tmp_path, f"""class A:
    def m(self): pass
    @classmethod
    def c(cls): pass
class B(A):
    def run(self): self.m(), super().m(), B.m(self)
    @classmethod
    def run_class(cls): cls.c(), super().c()
class C(A):
    def m(self): pass
    @classmethod
    def c(cls): pass
class D({bases}): pass
""")
    method = [('api.A.m', 'instance')]
    cls = [('api.A.c', 'class')]
    assert _edges(graph) == [method, [], method, [('api.A.m', 'none')], cls, [], cls]
    assert [s.status for s in graph.callsites] == [
        'candidate', 'unresolved', super_status, 'resolved',
        'candidate', 'unresolved', super_status]
    assert all(s.reason == 'known_override' for s in graph.callsites if s.status == 'candidate')


def test_interposed_member_only_affects_lookups_that_reach_it(tmp_path):
    graph = _build(tmp_path, """class Root:
    def m(self): pass
    def n(self): pass
class Base(Root):
    def n(self): pass
class B(Base):
    def m(self): pass
    def run(self): self.m(), super().m(), self.n(), super().n()
class C(Root):
    def m(self): pass
    def n(self): pass
class D(B, C): pass
class E(D):
    def n(self): pass
""")
    n = [('api.Base.n', 'instance')]
    assert _edges(graph) == [
        [('api.B.m', 'instance')], [], [('api.Root.m', 'instance')], n, [], n]
    assert [s.status for s in graph.callsites] == [
        'resolved', 'unresolved', 'candidate', 'candidate', 'unresolved', 'resolved']


def test_open_or_invalid_mro_and_direct_member_priority(tmp_path):
    graph = _build(tmp_path, """class A:
    def f(self): pass
class X(A, Missing):
    def g(self): self.f(), self.g()
class Y(Z): pass
class Z(Y, A): pass
class M: pass
class P(M, A): pass
class Q(A, M): pass
class Bad(P, Q): pass
class Dup(A, A): pass
class Wrong(object, A): pass
class Dynamic(make(), A): pass
def use(x): Z.f(x), Bad.f(x), Dup.f(x), Wrong.f(x), Dynamic.f(x)
""")
    assert _edges(graph) == [[], [('api.X.g', 'instance')]] + [[]] * 5


@pytest.mark.parametrize('member', [
    'm = other', 'from lib import m', '@property\n    def m(self): pass', 'class m: pass',
])
def test_member_mask_stops_inherited_lookup(tmp_path, member):
    graph = _build(tmp_path, f"""class A:
    def m(self): pass
class B(A):
    {member}
class C(B):
    def run(self): self.m()
""")
    assert _edges(graph) == [[]]


def test_replaced_inherited_member_and_receiver_write(tmp_path):
    (tmp_path / 'lib.py').write_text("""class A:
    def m(self): pass
    def n(self): pass
A.m = other
""", encoding='utf-8')
    graph = _build(tmp_path, """from lib import A as Base
class C(Base):
    def use(self):
        self.n = replacement
        self.m(), self.n(), C.m(self)
""")
    assert _edges(graph) == [[], [], []]
    assert all(s.reason == 'shadowed' for s in graph.callsites)


def test_explicit_subset_does_not_guess_missing_base(tmp_path):
    (tmp_path / '_base.py').write_text('class A:\n    def m(self): pass', encoding='utf-8')
    graph = _build(tmp_path, """import _base as lib
class C(lib.A):
    def use(self): self.m()
""")
    assert _edges(graph) == [[('_base.A.m', 'instance')]]
    partial = CallGraphAnalyzer(tmp_path, source_files=['api.py']).build()
    assert _edges(partial) == [[]]
    assert partial.callsites[0].reason == 'dynamic_receiver'


@pytest.mark.parametrize('order', [True, False])
def test_constructor_stages_do_not_compete(tmp_path, order):
    methods = ['    def __init__(self, x): pass', '    def __new__(cls, x): pass']
    source = 'class C:\n' + '\n'.join(methods if order else reversed(methods))
    graph = _build(tmp_path, source + """
def f(x): C(x), C.__new__(C, x), C.__init__(obj, x)
""")
    assert _edges(graph) == [
        [('api.C.__new__', 'class'), ('api.C.__init__', 'instance')],
        [('api.C.__new__', 'none')], [('api.C.__init__', 'none')]]
    assert [s.status for s in graph.callsites] == ['resolved'] * 3
    assert len(list(graph.iter_edges())) == 4


def test_independently_inherited_construction_stages(tmp_path):
    graph = _build(tmp_path, """class A:
    def __new__(cls): pass
class B:
    def __init__(self): pass
class Child(A, B): pass
class D(Child):
    def __init__(self): super().__init__()
class Empty: pass
def use(): A(), B(), Child(), D(), Empty()
""")
    create = ('api.A.__new__', 'class')
    init = ('api.B.__init__', 'instance')
    assert _edges(graph) == [
        [], [init], [create], [init], [create, init],
        [create, ('api.D.__init__', 'instance')], []]
    assert [s.status for s in graph.callsites] == ['unresolved'] + ['resolved'] * 5 + [
        'unresolved']


def test_partial_construction_and_competing_definitions(tmp_path):
    graph = _build(tmp_path, """class Partial(Missing):
    def __init__(self): pass
class Multiple:
    if flag:
        def __init__(self): pass
    else:
        def __init__(self): pass
class Meta(metaclass=Custom):
    def __init__(self): pass
def f(): Partial(), Multiple(), Meta()
""")
    assert [s.status for s in graph.callsites] == ['candidate'] * 3
    assert [len(s.targets) for s in graph.callsites] == [1, 2, 1]
    assert len({t.callee for _, t in graph.iter_edges()}) == 4


def test_aliased_constructors_and_replaced_stages(tmp_path):
    (tmp_path / 'lib.py').write_text("""class C:
    def __init__(self): pass
    def __new__(cls): pass
C.__new__ = other
""", encoding='utf-8')
    graph = _build(tmp_path, """from lib import C as Alias
import lib
def f(): Alias(), lib.C(), Alias.__new__(Alias)
""")
    assert _edges(graph) == [[('lib.C.__init__', 'instance')]] * 2 + [[]]
    assert [s.status for s in graph.callsites] == ['candidate', 'candidate', 'unresolved']


def test_local_and_inline_construction_with_independent_calls(tmp_path):
    (tmp_path / 'lib.py').write_text("""class A:
    def run(self): pass
class Worker(A):
    def build(self): pass
""", encoding='utf-8')
    graph = _build(tmp_path, """import lib as mod
from lib import Worker as W
async def f(flag):
    worker: Wrong = W()
    worker.run(); worker.run()
    if flag:
        w = mod.Worker(); w.run()
    mod.Worker().run()
    W().build().run()
""")
    run = [('lib.A.run', 'instance')]
    assert _edges(graph) == [
        [], run, run, [], run, [], run, [], [('lib.Worker.build', 'instance')], []]
    assert [s.status for s in graph.callsites] == [
        'resolved' if s.targets else 'unresolved' for s in graph.callsites]


def test_custom_allocator_limits_method_inference(tmp_path):
    graph = _build(tmp_path, """class A:
    def __new__(cls): return other
    def m(self): pass
class B(A): pass
def f():
    a = A(); a.m()
    B().m()
    B().missing()
""")
    new = [('api.A.__new__', 'class')]
    method = [('api.A.m', 'instance')]
    assert _edges(graph) == [new, method, new, method, new, []]
    assert [s.status for s in graph.callsites] == [
        'resolved', 'candidate', 'resolved', 'candidate', 'resolved', 'unresolved']
    assert [s.reason for s in graph.callsites if s.status == 'candidate'] == ['custom_new'] * 2


@pytest.mark.parametrize('statements', [
    'w = C(); alias = w; alias.m()',
    'a = w = C(); w.m()',
    'w, = (C(),); w.m()',
    'w = C() if flag else D(); w.m()',
    'w = C(); w = C(); w.m()',
    'w = C(); w.m(); del w',
    'w = C(); w.m = other; w.m()',
    'w = C(); [w.m() for w in items]',
    'w = C()\n    if flag: w.m()',
    'if flag: w = C()\n    w.m()',
    'if flag: w = C()\n    else: w.m()',
    'w.m(); w = C()',
    'w: C; w.m()',
    'global w; w = C(); w.m()',
    'flag = C(); flag.m()',
    'w = C()\n    def inner(): w.m()',
    'w = make(); w.m()',
    'w = C(); obj.w.m(); [w][0].m()',
    'C = callback; C().m()',
])
def test_local_inference_boundaries(tmp_path, statements):
    graph = _build(tmp_path, f"""class C:
    def __init__(self): pass
    def m(self): pass
def make(): pass
def f(flag):
    {statements}
""")
    assert not any(t.callee.qualname == 'C.m' for _, t in graph.iter_edges())
    if 'C()' in statements and 'C = callback' not in statements:
        assert any(t.callee.qualname == 'C.__init__' for _, t in graph.iter_edges())


def test_incomplete_ancestry_and_duplicate_classes(tmp_path):
    graph = _build(tmp_path, """class A(Missing):
    def f(self): pass
class B:
    def f(self): pass
class B:
    def f(self): pass
def use():
    a = A(); a.f()
    B().f()
""")
    assert _edges(graph) == [[], [('api.A.f', 'instance')], [], []]
    assert graph.callsites[1].status == 'candidate'


def test_import_alias_replacements_are_scoped(tmp_path):
    (tmp_path / 'lib.py').write_text("""class A:
    def m(self): pass
    def __init__(self): pass
""", encoding='utf-8')
    (tmp_path / 'other.py').write_text('from lib import A\ndef f(): A().m()', encoding='utf-8')
    graph = _build(tmp_path, """from lib import A as C
C.m = replace
C.__init__ = other
class Child(C):
    def run(self): self.m()
def use():
    obj = C()
    obj.m()
    C().m()
    Child()
""")
    assert _edges(graph) == [[]] * 6 + [
        [('lib.A.__init__', 'instance')], [('lib.A.m', 'instance')]]
    assert all(s.reason == 'shadowed' for s in graph.callsites[:6])


def test_nested_base_uses_class_statement_environment(tmp_path):
    graph = _build(tmp_path, """class Base:
    def m(self): pass
class Outer:
    class Base:
        def m(self): pass
    class Inner(Base):
        def use(self): self.m()
""")
    assert _edges(graph) == [[('api.Outer.Base.m', 'instance')]]


def test_local_class_patch_cannot_restore_member_via_inline_instance(tmp_path):
    graph = _build(tmp_path, """class A:
    def m(self): pass
def f():
    A.m = replacement
    A().m()
def g():
    A().m()
""")
    assert _edges(graph) == [[], [], [], [('api.A.m', 'instance')]]


def test_hierarchy_cache_is_build_local_and_preserves_shared_ancestry(tmp_path):
    source = """class Base:
    def __init__(self): pass
    def f(self): pass
class Left(Base): pass
class Right(Base): pass
class Both(Left, Right):
    def g(self): self.f(), self.f()
if flag:
    class Either(Left): pass
else:
    class Either(Right): pass
def use(): Either(), Either.f(obj)
"""
    first = _build(tmp_path, source)
    builder = CallGraphAnalyzer(tmp_path)
    assert builder.build() == first
    assert [s.status for s in first.callsites] == ['resolved'] * 2 + ['candidate'] * 2
    assert _edges(first) == [[('api.Base.f', 'instance')]] * 2 + [
        [('api.Base.__init__', 'instance')], [('api.Base.f', 'none')]]
    path = tmp_path / 'api.py'
    path.write_text(source.replace('Right(Base)', 'Right(Missing)'), encoding='utf-8')
    assert not builder.build().callsites[0].targets


def test_inheritance_budget_and_iterative_termination(tmp_path):
    from pcresolve import AnalysisLimitExceeded, AnalysisLimits

    source = 'class A0:\n    def run(self): pass\n'
    source += ''.join(f'class A{i}(A{i - 1}): pass\n' for i in range(1, 120))
    graph = _build(tmp_path, source + 'def f(x): A119.run(x)')
    assert _edges(graph) == [[('api.A0.run', 'none')]]
    with pytest.raises(AnalysisLimitExceeded):
        CallGraphAnalyzer(tmp_path, limits=AnalysisLimits(max_work=2000)).build()
