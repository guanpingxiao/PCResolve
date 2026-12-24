## @package scripts.experiments.cg_e1.join
#  Contrast ownership with frozen independent labels at exact source spans.
#  按完整区间对比独立标签和归属，避免把归属当作内部调用边。

import posixpath
import sys
from collections import Counter, defaultdict

from capture import CACHE, OUT, lines, read, records, save, is_test

CATEGORIES = (
    "Python Builtin",
    "Standard Library",
    "External Third-party Library",
    "Local",
    "Unknown",
    "Ambiguous Ownership",
    "Unmatched",
)
EXTERNAL = CATEGORIES[:3]
GROUPS = ("all", "test", "non_test")


def key(path, span):
    return (posixpath.normpath(path.replace("\\", "/")), *span)


def category(matches, roots, stdlib):
    if not matches:
        return CATEGORIES[6]
    owners = {name for m in matches for name in [m["top_library"], *m["alternatives"]] if name}
    if len(owners) > 1:
        return CATEGORIES[5]
    name = next(iter(owners), "unknown")
    if name == "unknown":
        return CATEGORIES[4]
    if name == "python":
        return CATEGORIES[0]
    if name == "local" or name in roots:
        return CATEGORIES[3]
    return CATEGORIES[1 if name in stdlib else 2]


def match_count(hits):
    return ("unmatched", "unique", "multiple")[min(2, len(hits))]


def assess(r, owners, roots, stdlib):
    oc = category(owners, roots, stdlib)
    u = r["category"]
    external = oc in EXTERNAL
    strong = False
    if len(owners) == 1 and external:
        m = owners[0]
        strong = m["confidence"] >= 0.9 and (
            (u == "U1" and oc == EXTERNAL[0] and m["reason"] == "BUILTIN")
            or (
                u == "U2"
                and oc in EXTERNAL[1:]
                and m["reason"] == "DIRECT_IMPORT"
                and r["trace"][0].split(".")[0] == m["top_library"]
            )
        )
    if u in ("U1", "U2"):
        agree = (
            oc == EXTERNAL[0]
            if u == "U1"
            else oc in EXTERNAL[1:] and r["trace"][0].split(".")[0] == owners[0]["top_library"]
        )
        contrast = (
            "consistent"
            if agree
            else ("conflict" if external or oc == "Local" else "unconfirmed")
        )
    elif external:
        contrast = (
            "conflict" if (r["candidate_targets"] or u in ("U3", "U11")) else "extra_signal"
        )
    else:
        contrast = "other"
    return dict(
        owner_class=oc,
        ownership=owners,
        match=match_count(owners),
        strict_external=strong,
        contrast=contrast,
    )


def section():
    return dict(
        all_match=Counter(),
        unresolved_match=Counter(),
        owners=Counter({name: 0 for name in CATEGORIES}),
        original_top=Counter(),
        owner_reasons=Counter(),
        contrast=Counter(),
        counts=Counter(),
        reason_x_owner=defaultdict(Counter),
        category_x_owner=defaultdict(Counter),
        owner_x_level=defaultdict(Counter),
        contrast_x_category=defaultdict(Counter),
    )


def run(lib, label=None):
    label = label or lib
    stdlib = set(sys.stdlib_module_names)
    defs = list(records(CACHE / (lib + ".defs")))
    data = read(OUT / (lib + "_input.json"))
    roots = {f.split("/")[0].split(".")[0] for f in data["files"]}
    roots.update(m.split(".")[0] for f, m, q, sp in defs)
    owner_file = CACHE / (label + ".owners")
    owners = defaultdict(list)
    for m in records(owner_file):
        owners[key(m["file"], m["span"])].append(m)
    tables = {g: section() for g in GROUPS}
    seen = Counter()
    for i, span, _, _, _ in records(CACHE / (lib + ".sites")):
        f = defs[i][0]
        k = key(f, span)
        seen[k] += 1
        for g in ("all", "test" if is_test(f) else "non_test"):
            tables[g]["all_match"][match_count(owners.get(k, ()))] += 1
    assert max(seen.values()) == 1

    def generate():
        for r in records(CACHE / (lib + ".raw")):
            hits = owners.get(key(r["file"], r["span"]), [])
            result = assess(r, hits, roots, stdlib)
            r.update(result)
            oc = result["owner_class"]
            u = r["category"]
            for g in ("all", "test" if r["test"] else "non_test"):
                part = tables[g]
                part["unresolved_match"][result["match"]] += 1
                part["owners"][oc] += 1
                part["reason_x_owner"][r["original_reason"]][oc] += 1
                part["category_x_owner"][u][oc] += 1
                part["owner_x_level"][oc][r["level"]] += 1
                part["contrast"][result["contrast"]] += 1
                part["contrast_x_category"][result["contrast"]][u] += 1
                c = part["counts"]
                c["strict_external"] += int(result["strict_external"])
                c["residual"] += int(not result["strict_external"])
                c["residual_no_class_extension"] += int(
                    not result["strict_external"] and u not in ("U3", "U11")
                )
                c["admitted_conflicts"] += int(bool(r["admit"]) and oc in EXTERNAL)
                c["extra_outside_L0"] += int(
                    result["contrast"] == "extra_signal" and r["level"] != "L0"
                )
                if len(hits) == 1:
                    part["original_top"][hits[0]["top_library"]] += 1
                    part["owner_reasons"][hits[0]["reason"]] += 1
            yield r

    name = "" if label == "pandas" else label + "_"
    lines(OUT / (name + "unresolved_callsites.jsonl"), generate())
    for g, x in tables.items():
        assert sum(x["owners"].values()) == data["metrics"][g]["unresolved"]
    meta = dict(
        tables=tables,
        owner_only=sum(len(v) for k, v in owners.items() if k not in seen),
        roots=sorted(roots),
        stdlib=sorted(stdlib),
        run=read(OUT / (label + "_ownership_run.json")),
    )
    save(OUT / (name + "ownership_comparison.json"), meta)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        run(name.split("_")[0], name)
