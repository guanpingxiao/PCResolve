## @package scripts.experiments.cg_e1.summarize
#  Summarize the frozen, ownership-independent classifications.
#  汇总独立分类，区分候选、模拟加入和样本复核。

from collections import Counter, defaultdict
from capture import CACHE, OUT, LIBRARIES, read, save, records
from join import GROUPS

REASONS = (
    "dynamic_receiver",
    "blocked",
    "unknown",
    "outside_scope",
    "shadowed",
    "alias_cycle",
    "alias_limit",
)
LEVELS = ("L0", "L1", "L2", "L3", "L4", "L5", "LX")
COSTS = ("none", "low", "medium", "medium", "high", "unbounded", "undetermined")
RISKS = (
    "misclassification",
    "unstable exports",
    "override",
    "mutation and branching",
    "type merging",
    "dynamic dispatch",
    "unknown",
)


def summarize(rows, group):
    if group != "all":
        rows = [r for r in rows if r["test"] == (group == "test")]
    total = len(rows)
    pool = sum(r["level"] not in ("L0", "LX") for r in rows)

    def info(items):
        keys = [(r["caller_id"], tuple(k)) for r in items for k in r["target_keys"]]
        sample = items[:2]
        p = sum(r["level"] not in ("L0", "LX") for r in items)
        return dict(
            count=len(items),
            percent=round(len(items) * 100 / total, 3) if total else None,
            potential_sites=p,
            share_of_L1_L5=round(100 * p / pool, 3) if pool else None,
            files=len({r["file"] for r in items}),
            callers=len({r["caller_id"] for r in items}),
            frequent=Counter(r["leaf"] or "<expression>" for r in items).most_common(12),
            examples=[
                {k: r[k] for k in ("caller", "file", "span", "expression", "evidence")}
                for r in sample
            ],
            candidates=sum(bool(r["target_keys"]) for r in items),
            site_targets=len(keys),
            targets=len({t for _, t in keys}),
            pairs=len(set(keys)),
            admitted=sum(bool(r["admit"]) for r in items),
            confidence=Counter(r["confidence"] for r in items),
            tags=Counter(t for r in items for t in set(r["tags"] + r["trace"]) if "." not in t),
            evidence=Counter(r["evidence"] for r in items),
            categories=Counter(r["category"] for r in items),
            levels=Counter(r["level"] for r in items),
        )

    def partition(key, names):
        buckets = defaultdict(list)
        for r in rows:
            buckets[r[key]].append(r)
        out = {k: info(buckets[k]) for k in dict.fromkeys([*names, *buckets])}
        assert sum(d["count"] for d in out.values()) == total
        return out

    classes = [r for r in rows if r["category"] == "U3"]
    constructors = Counter()
    for r in classes:
        c = r["constructor"]
        constructors["complete_mro"] += int(c["mro_complete"])
        for name in ["__init__", "__new__"]:
            for status in ["direct", "inherited"]:
                constructors[name + status] += int(c[name][status])
        constructors["both_direct"] += int(c["__init__"]["direct"] and c["__new__"]["direct"])
        constructors["no_indexed_method"] += int(
            not c["__init__"]["origin"] and not c["__new__"]["origin"]
        )
    levels = partition("level", LEVELS)
    for k, cost, risk in zip(LEVELS, COSTS, RISKS):
        levels[k].update(cost=cost, risk=risk)
    api = {
        k: info(
            [r for r in rows if r["leaf"] == k and r["expression"].startswith("pd." + k + "(")]
        )
        for k in ["DataFrame", "Series", "date_range", "read_csv"]
    }
    star = info([r for r in rows if "star" in r["trace"]])
    return dict(
        all=info(rows),
        reasons=partition("original_reason", REASONS),
        categories=partition("category", ["U" + str(i) for i in range(1, 13)]),
        levels=levels,
        constructors=constructors,
        api=api,
        star=star,
    )


def run():
    comparison = {}
    for lib in LIBRARIES:
        rows = list(records(CACHE / (lib + ".raw")))
        source = read(OUT / (lib + "_input.json"))
        result = {g: summarize(rows, g) for g in GROUPS}
        metrics = source["metrics"]
        for g, m in metrics.items():
            assert m["unresolved"] == result[g]["all"]["count"]
            m["reasons"] = result[g]["reasons"]
        comparison[lib] = dict(
            version=source["version"],
            metrics=metrics,
            summary={g: result[g]["all"] for g in GROUPS},
        )
        if lib == "pandas":
            save(OUT / "baseline_metrics.json", metrics)
            save(OUT / "recoverability_summary.json", {g: result[g]["levels"] for g in GROUPS})
        prefix = "" if lib == "pandas" else lib + "_"
        save(OUT / (prefix + "classification_summary.json"), result)
        del rows
    save(OUT / "library_comparison.json", comparison)


if __name__ == "__main__":
    run()
