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
