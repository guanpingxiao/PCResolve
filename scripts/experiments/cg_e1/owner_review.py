## @package scripts.experiments.cg_e1.owner_review
#  Keep cross-tables, disagreements and reviewer decisions traceable.
#  保存归属交叉表、分歧和独立复核证据。

import sys
from collections import Counter, defaultdict

from capture import CACHE, OUT, lines, read, records, save
from join import CATEGORIES, GROUPS
from review import decisions
from summarize import REASONS, LEVELS


def render(prefix, name):
    tables = read(OUT / (prefix + "ownership_comparison.json"))["tables"]
    md = [
        "# Ownership 对照交叉表",
        "",
        "按调用点计数。表中 0 包括观察不到该组合的情况。归属不等于函数定义。",
        "",
    ]
    axes = [
        ("reason_x_owner", REASONS, CATEGORIES),
        ("category_x_owner", ["U" + str(i) for i in range(1, 13)], CATEGORIES),
        ("owner_x_level", CATEGORIES, LEVELS),
    ]
    for g in GROUPS:
        part = tables[g]
        md.extend(["## " + g, ""])
        for k in ["all_match", "unresolved_match"]:
            cells = [f"{c} {part[k].get(c, 0)}" for c in ["unique", "multiple", "unmatched"]]
            md.extend([k + "  ·  " + " / ".join(cells), ""])
        for k, y, x in axes:
            md.append("|" + k + "|" + "|".join(x) + "|")
            md.append("|---|" + "---:|" * len(x))
            total = 0
            for label in y:
                ns = [part[k].get(label, {}).get(col, 0) for col in x]
                total += sum(ns)
                md.append("|" + label + "|" + "|".join(map(str, ns)) + "|")
            assert total == sum(part["owners"].values())
            md.append("")
    (OUT / (name + "_tables.md")).write_text("\n".join(md), encoding="utf8")
    answers = decisions(OUT / (name + "_labels.txt"))
    scores = defaultdict(Counter)
    reviewed = []
    for i, r in enumerate(records(CACHE / (name + "_review.jsonl"))):
        label, note = answers[i]
        r.update(id=i, review=label, basis=note, reviewer="Codex source review")
        scores[r["owner_class"]][label] += 1
        reviewed.append(r)
    assert len(reviewed) == len(answers)
    lines(OUT / (name + "_sampled.jsonl"), reviewed)
    save(OUT / (name + "_checks.json"), scores)

    def conflicts():
        for row in records(OUT / (prefix + "unresolved_callsites.jsonl")):
            if row["contrast"] == "conflict" or row["match"] != "unique":
                yield row

    lines(OUT / (name + "_conflicts.jsonl"), conflicts())


if __name__ == "__main__":
    render(*sys.argv[1:])
