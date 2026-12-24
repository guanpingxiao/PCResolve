## @package tests.experiments.cg_e1.test_experiment
#  Check experiment-only evidence, controls and graph deltas.

import sys
from collections import Counter
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "scripts/experiments/cg_e1"))
from capture import is_test
from classify import audit
from impact import reach, delta
from compare import match_nodes
from join import key, category, match_count

sys.path.pop(0)


def test_scope_partitions():
    assert is_test("src/a/tests/module.py")
    assert not is_test("a/test_util.py")


def test_duplicate_definition_keys_are_not_last_writer_wins():
    assert match_nodes([("a", "C.f", 3), ("a", "C.f", 3)], [("a", "C.f", 3)]) == {}
    assert match_nodes([("a", "C.f", 3)], [("a", "D.f", 3)]) == {}


def test_all_entry_reachability_and_cycles():
    base = reach(5, {(0, 1), (1, 2), (3, 3)})
    extra = reach(5, {(0, 1), (1, 2), (3, 3), (2, 1), (1, 4)})
    assert base[0][0] == 7 and extra[0][0] == 23
    out = delta(base, extra, range(5))
    assert out["affected"] == 3 and out["max_gain"] == 2
    assert out["newly_cyclic_nodes"] == 2


def test_only_supported_sources_produce_edges(tmp_path):
    (tmp_path / "a.py").write_text(
        "class Parent:\n    def run(self): pass\nclass C(Parent):\n"
        "    def f(self): self.run()\ndef helper(): pass\n",
        encoding="utf8",
    )
    (tmp_path / "api.py").write_text("from a import *\n", encoding="utf8")
    (tmp_path / "b.py").write_text(
        "from api import helper, C\nimport numpy as np\n"
        "def f(x, cb):\n    obj = C()\n    alias = obj\n"
        "    helper(), alias.run(), x.append(), cb(), len(x), np.array(x)\n"
        "    factory().other(), x.field.run()\n"
        "def g(len): len(1)\n",
        encoding="utf8",
    )
    rows = list(audit(tmp_path, "a"))
    assert len(rows) == len({(r["file"], tuple(r["span"])) for r in rows})
    by_call = {r["expression"]: r for r in rows}
    for text, expected in [
        ("C()", "U3"),
        ("helper()", "U4"),
        ("self.run()", "U5"),
        ("alias.run()", "U6"),
        ("x.append()", "U7"),
        ("x.field.run()", "U8"),
        ("factory().other()", "U9"),
        ("cb()", "U10"),
        ("len(x)", "U1"),
        ("np.array(x)", "U2"),
    ]:
        assert by_call[text]["category"] == expected
    assert by_call["len(1)"]["category"] != "U1"
    assert by_call["self.run()"]["candidate_targets"] == ["a.Parent.run"]


@pytest.mark.parametrize(
    "source",
    [
        "obj = A()\n    obj = unknown()",
        "obj = A() if cond else B()",
    ],
)
def test_rebinding_never_enters_high_confidence_union(tmp_path, source):
    (tmp_path / "a.py").write_text(
        "class A:\n    def m(self): pass\nclass B(A): pass\n"
        "def run(cond):\n    " + source + "\n    obj.m()\n",
        encoding="utf8",
    )
    (row,) = [r for r in audit(tmp_path, "a") if r["expression"] == "obj.m()"]
    assert not row["admit"]


def test_coordinates_require_both_endpoints_and_normalized_paths():
    assert key(r"a\b.py", [3, 4, 5, 6]) == key("./a/b.py", [3, 4, 5, 6])
    assert key("a/b.py", [3, 4, 5, 6]) != key("a/b.py", [3, 4, 5, 7])
    assert category([], set(), set()) == "Unmatched"


def test_same_owner_alternative_and_local_collision():
    hits = [dict(top_library="os", alternatives=["os"])]
    assert category(hits, set(), {"os"}) == "Standard Library"
    assert category(hits, {"os"}, {"os"}) == "Local"
    hits.append(dict(top_library="other", alternatives=[]))
    assert match_count(hits) == "multiple"
    assert category(hits, set(), {"os"}) == "Ambiguous Ownership"
    assert category([dict(top_library="python", alternatives=["local"])], set(), set()) == (
        "Ambiguous Ownership"
    )


def test_independent_ownership_control(tmp_path):
    from pcresolve import CallGraphAnalyzer, ProjectAnalyzer

    (tmp_path / "mod.py").write_text(
        "import numpy as np\nimport os\nfrom datetime import datetime\n"
        'def f(x):\n    len(x)\n    isinstance(x,str)\n    os.path.join("a","b")\n'
        "    datetime.now()\n    np.array(x)\n    a=[]\n    a.append(x)\n"
        "    x.append(1)\n    np.array(x).sum()\ndef g(len,x):return len(x)\n",
        encoding="utf8",
    )
    data = ProjectAnalyzer(str(tmp_path)).analyze()
    owners = {
        key(
            Path(c.file_path).relative_to(tmp_path).as_posix(),
            [c.lineno, c.col_offset, c.end_lineno, c.end_col_offset],
        ): c.top_library
        for c in data.all_api_calls
    }
    graph = CallGraphAnalyzer(tmp_path).build()
    actual = Counter(
        (s.reason, owners[key(s.span.file_path, s.span.coordinates)]) for s in graph.callsites
    )
    assert actual == Counter(
        {
            ("unknown", "python"): 2,
            ("outside_scope", "os"): 1,
            ("outside_scope", "datetime"): 1,
            ("outside_scope", "numpy"): 2,
            ("dynamic_receiver", "numpy"): 1,
            ("dynamic_receiver", "python"): 1,
            ("dynamic_receiver", "unknown"): 1,
            ("shadowed", "local"): 1,
        }
    )
