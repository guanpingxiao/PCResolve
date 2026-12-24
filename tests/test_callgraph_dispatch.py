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
