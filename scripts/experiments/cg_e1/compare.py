## @package scripts.experiments.cg_e1.compare
#  Compare unique definitions and preserve ambiguous site alignments.
#  对齐唯一定义，保留无法归并的调用点。

from collections import Counter, defaultdict

from capture import CACHE, OUT, records, save, lines, is_test


def match_nodes(left, right):
    a, b = Counter(left), Counter(right)
    ids = {node: i for i, node in enumerate(left) if a[node] == 1}
    return {i: ids[node] for i, node in enumerate(right) if b[node] == 1 and node in ids}


def run(lib):
    defs = list(records(CACHE / (lib + ".defs")))
    left = [(f, q, sp[0]) for f, m, q, sp in defs]
    right = list(map(tuple, records(CACHE / (lib + ".nodes"))))
    lookup = match_nodes(left, right)
    shared = set(lookup.values())
    pc = {(i, t) for i, _, _, _, targets in records(CACHE / (lib + ".sites")) for t, _ in targets}
    c2 = set(map(tuple, records(CACHE / (lib + ".edges"))))
    a = {(i, t) for i, t in pc if i in shared and t in shared}
    b = {(lookup[i], lookup[t]) for i, t in c2 if i in lookup and t in lookup}
    summary = dict(
        aligned=len(shared),
        unmapped_pcr=len(left) - len(shared),
        unmapped_c2=len(right) - len(shared),
        excluded_pcr=len(pc) - len(a),
        excluded_c2=len(c2) - len(b),
    )
    indexes = defaultdict(list)
    by_name = defaultdict(list)
    by_class = defaultdict(list)
    for row in records(CACHE / (lib + ".raw")):
        i = row["caller_id"]
        item = (row["span"], row["category"], row["admit"])
        by_name[i, row["leaf"]].append(item)
        for key in row["target_keys"]:
            indexes[i, tuple(key)].append(item)
        if "class_target" in row:
            by_class[i, row["class_target"]].append(item)

    def emit():
        for source, pairs in [("both", a & b), ("pcr", a - b), ("c2", b - a)]:
            alignment = Counter()
            categories = Counter()
            for i, t in sorted(pairs):
                f, m, q, sp = defs[t]
                owner, _, name = q.rpartition(".")
                hits = indexes[i, left[t]]
                ctor = name in ("__init__", "__new__")
                if hits:
                    kind = "candidate"
                elif ctor and by_class[i, m + "." + owner]:
                    hits = by_class[i, m + "." + owner]
                    kind = "class_only"
                else:
                    hits = by_name[i, name]
                    kind = "name_only" if hits else "unmapped"
                if len(hits) > 1:
                    kind += "_multiple"
                alignment[kind] += 1
                if kind == "candidate":
                    categories[hits[0][1]] += 1
                yield dict(
                    source=source,
                    caller=i,
                    target=t,
                    caller_key=left[i],
                    target_key=left[t],
                    constructor=ctor,
                    alignment=kind,
                    possible_sites=hits,
                )
            summary[source] = dict(
                count=len(pairs),
                alignment=alignment,
                unique_candidate_categories=categories,
                constructors=sum(
                    left[t][1].split(".")[-1] in ("__new__", "__init__") for _, t in pairs
                ),
                test=sum(is_test(left[i][0]) for i, _ in pairs),
            )

    lines(OUT / (lib + "_pairs.jsonl"), emit())
    save(
        OUT / ("code2flow_comparison.json" if lib == "pandas" else lib + "_comparison.json"),
        summary,
    )


if __name__ == "__main__":
    import sys

    for lib in sys.argv[1:]:
        run(lib)
