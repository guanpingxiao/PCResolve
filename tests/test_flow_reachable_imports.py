from types import SimpleNamespace

import pytest

from pcresolve.flow.runtime.analysis_run import FlowRunMixin


@pytest.mark.parametrize(
    "imported, expected",
    [
        ("pkg.a.b", {"pkg.a.b"}),
        ("pkg.a.b.C.method", {"pkg.a.b"}),
        ("pkg.ab.f", {"pkg"}),
        ("pkg2.a", set()),
        ("broken.sub.attr", {"broken.sub"}),
    ],
)
def test_reachable_uses_longest_dotted_module(imported, expected):
    graph = SimpleNamespace(
        imports={
            "entry": {"first": imported, "again": imported},
            "pkg": {},
            "pkg.a": {},
            "pkg.a.b": {"cycle": "entry.f"},
        },
        index_boundaries=[{"module": "broken.sub"}],
    )

    assert FlowRunMixin._reachable_modules(graph, "entry") == {"entry"} | expected
