import ast

import pytest

from pcresolve import FlowAnalyzer
from pcresolve.flow.proofs.protocols import _runtime_namespace as namespace
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimitExceeded, AnalysisLimits


def test_namespace_uses_current_imports_and_checks_receiver_kind(tmp_path):
    (tmp_path / "a.py").write_text(
        "class Outer:\n"
        "    class Inner: pass\n"
        "def change():\n"
        "    d = globals()\n"
        "    d.Outer.bad = 1\n"
        "    Outer.Inner.flag = 1\n",
        encoding="utf-8",
    )
    (tmp_path / "b.py").write_text(
        "import late as alias\n"
        "import a as original\n"
        "def edit():\n"
        "    alias.value = 2\n"
        "    del original.Outer.Inner.flag\n",
        encoding="utf-8",
    )
    analyzer = FlowAnalyzer(project_root=tmp_path)
    analyzer._index()

    changed, evidence = namespace.writes(analyzer)
    assert changed == {"a.Outer.Inner": {"flag"}, "late": {"value"}}
    assert [
        (item["module"], item["name"], item["function"]["qualname"], item["evidence"]["lineno"])
        for item in evidence
    ] == [
        ("a.Outer.Inner", "flag", "change", 6),
        ("late", "value", "edit", 4),
        ("a.Outer.Inner", "flag", "edit", 5),
    ]


def test_namespace_exhaustion_never_caches_a_partial_proof(tmp_path, monkeypatch):
    code = "def edit():\n    globals()['key'] = 1\n"
    (tmp_path / "edit.py").write_text(code, encoding="utf-8")
    work = 2 * sum(1 for node in ast.parse(code).body for _ in ast.walk(node))
    analyzer = FlowAnalyzer(project_root=tmp_path)
    analyzer._index()
    assert analyzer._runtime_namespace_cache is False

    monkeypatch.setattr(namespace, "_LIMIT", work - 1)
    assert namespace.writes(analyzer) is None
    monkeypatch.setattr(namespace, "_LIMIT", work)
    assert not namespace.unmodified(analyzer, "edit.other")

    analyzer._analysis_budget = AnalysisBudget(AnalysisLimits())
    analyzer._index()
    analyzer._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=work - 1))
    with pytest.raises(AnalysisLimitExceeded):
        namespace.writes(analyzer)
    assert namespace.writes(analyzer) is None

    analyzer._analysis_budget = AnalysisBudget(AnalysisLimits())
    analyzer._index()
    analyzer._analysis_budget = AnalysisBudget(AnalysisLimits(max_work=work))
    result = namespace.writes(analyzer)
    assert result[0] == {"edit": {"key"}}
    assert namespace.writes(analyzer) is result
    assert analyzer._analysis_budget.work == work
