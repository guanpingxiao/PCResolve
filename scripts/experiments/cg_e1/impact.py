## @package scripts.experiments.cg_e1.impact
#  Compare exact reflexive reachability on SCC condensation graphs.
#  强连通分量缩点后比较包含起点的精确可达集合。

from collections import defaultdict
from capture import CACHE, OUT, is_test, records, save


def reach(n, edges):
    graph = [[] for _ in range(n)]
    rev = [[] for _ in range(n)]
    for a, b in sorted(edges):
        graph[a].append(b)
        rev[b].append(a)
    seen = set()
    order = []
    for v in range(n):
        work = [v]
        while work:
            u = work.pop()
            if u < 0:
                order.append(~u)
            elif u not in seen:
                seen.add(u)
                work.append(~u)
                work.extend(graph[u])
    ids = [-1] * n
    components = []
    for v in reversed(order):
        if ids[v] != -1:
            continue
        todo = [v]
        group = []
        while todo:
            u = todo.pop()
            if ids[u] == -1:
                ids[u] = len(components)
                group.append(u)
                todo.extend(rev[u])
        components.append(group)
    masks = [0] * n
    cyclic = set()
    groups = set()
    for i in reversed(range(len(components))):
        members = components[i]
        mask = 0
        for u in members:
            mask |= 1 << u
            for v in graph[u]:
                if ids[v] != i:
                    assert ids[v] > i
                    mask |= masks[v]
        for u in members:
            masks[u] = mask
        if len(members) > 1 or (members[0], members[0]) in edges:
            cyclic.update(members)
            groups.add(tuple(sorted(members)))
    return masks, cyclic, groups


def delta(before, after, entries):
    gains = []
    union = 0
    for i in entries:
        assert before[0][i] & after[0][i] == before[0][i]
        new = after[0][i] ^ before[0][i]
        if new:
            union |= new
            gains.append((bin(new).count("1"), i))
    total = sum(g for g, _ in gains)
    top = max(gains, default=(0, None))
    return dict(
        entries=len(entries),
        affected=len(gains),
        additional_entry_target_pairs=total,
        distinct_new_targets=bin(union).count("1"),
        average_affected=total / len(gains) if gains else 0,
        max_gain=top[0],
        max_entry_id=top[1],
        newly_cyclic_nodes=len((after[1] - before[1]) & set(entries)),
    )


def run(lib):
    defs = list(records(CACHE / (lib + ".defs")))
    n = len(defs)
    by_key = {(f, q, sp[0]): i for i, (f, m, q, sp) in enumerate(defs)}
    edges = {
        (i, t) for i, _, _, _, targets in records(CACHE / (lib + ".sites")) for t, _ in targets
    }
    base = reach(n, edges)
    scenarios = defaultdict(list)
    for row in records(CACHE / (lib + ".raw")):
        if row["admit"]:
            (key,) = row["target_keys"]
            edge = (row["caller_id"], by_key[tuple(key)])
            scenarios[row["admit"]].append(edge)
            scenarios["union"].append(edge)
    result = dict(
        definitions=n,
        base_pairs=len(edges),
        cyclic_scc=len(base[2]),
        cyclic_nodes=len(base[1]),
        scenarios={},
    )
    non_test = [i for i, d in enumerate(defs) if not is_test(d[0])]
    for name in ["imports", "hierarchy", "instances", "union"]:
        added = set(scenarios[name]) - edges
        after = reach(n, edges | added)
        row = dict(
            site_edges=len(scenarios[name]),
            added_pairs=len(added),
            non_test_site_edges=sum(not is_test(defs[i][0]) for i, _ in scenarios[name]),
            non_test_added_pairs=sum(not is_test(defs[i][0]) for i, _ in added),
            cyclic_scc_after=len(after[2]),
            new_or_merged_scc=len(after[2] - base[2]),
            new_self_edges=sum(a == b for a, b in added),
            all=delta(base, after, range(n)),
            non_test=delta(base, after, non_test),
        )
        for group in ["all", "non_test"]:
            i = row[group]["max_entry_id"]
            if i is not None:
                row[group]["max_entry"] = defs[i]
        result["scenarios"][name] = row
    save(OUT / ("reachability_impact.json" if lib == "pandas" else lib + "_impact.json"), result)


if __name__ == "__main__":
    from capture import LIBRARIES

    for lib in LIBRARIES:
        run(lib)
