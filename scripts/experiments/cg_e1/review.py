## @package scripts.experiments.cg_e1.review
#  Join frozen samples to separately recorded source review decisions.
#  将固定样本和独立的源码复核记录对齐。

from collections import Counter, defaultdict
import random
from capture import CACHE, OUT, records, lines, save, digest
from samples import SEED, enrich
from join import EXTERNAL


def decisions(file):
    answers = {}
    for line in file.read_text(encoding="utf-8-sig").splitlines():
        ids, label, reason = line.split("|")
        for token in ids.split():
            v = token.split("-")
            for i in range(int(v[0]), int(v[-1]) + 1):
                assert i not in answers
                answers[i] = label, reason
    return answers


def select_owners(prefix):
    rng = random.Random(SEED)
    defs = list(records(CACHE / "pandas.defs"))
    pool = defaultdict(list)
    for r in records(OUT / (prefix + "unresolved_callsites.jsonl")):
        if r["owner_class"] in EXTERNAL:
            pool[r["owner_class"], r["test"]].append(r)
    for k in EXTERNAL:
        for test in [False, True]:
            group = pool[k, test]
            for r in rng.sample(group, min(6, len(group))):
                yield enrich(r, defs)


def run():
    review = CACHE / "review.jsonl"
    labels = decisions(OUT / "decisions.txt")
    candidates = decisions(OUT / "targets.txt")
    assert len(labels) == 580
    stats = defaultdict(Counter)
    stats2 = defaultdict(Counter)
    edges = defaultdict(Counter)
    targets = defaultdict(Counter)
    result = []
    for i, r in enumerate(records(review)):
        label, reason = labels[i]
        r.update(id=i, review=label, basis=reason, reviewer="Codex source review")
        if "source" in r:
            edges[r["source"]][label] += 1
            if r["source"] == "c2":
                edges["c2_ctor" if r["constructor"] else "c2_other"][label] += 1
                edges["c2_" + r["alignment"]][label] += 1
        else:
            c = r["category"]
            agree = c == label
            r["agreement"] = agree
            group = "test" if r["test"] else "non_test"
            for name in [c, group, "all"]:
                stats[name]["agree" if agree else "disagree"] += 1
            stats2[c][label] += 1
            assert bool(r["candidate_targets"]) == (i in candidates)
            verdict, note = candidates.get(i, ("none", "no function candidate"))
            r.update(candidate_verdict=verdict, candidate_basis=note)
            for name in [c, "all", r["admit"] or "not_admitted"]:
                targets[name][verdict] += 1
        result.append(r)
    assert len(result) == 580
    lines(OUT / "sampled_cases.jsonl", result)
    save(
        OUT / "validation_results.json",
        dict(
            seed=SEED,
            review_sha256=digest(review),
            reviewer="Codex source review, not human ground truth",
            categories=stats,
            confusion=stats2,
            edges=edges,
            candidates=targets,
        ),
    )


if __name__ == "__main__":
    import sys

    if sys.argv[1:]:
        lines(CACHE / "owner_review.jsonl", select_owners(sys.argv[1]))
    else:
        run()
