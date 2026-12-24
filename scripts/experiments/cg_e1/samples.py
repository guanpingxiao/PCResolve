## @package scripts.experiments.cg_e1.samples
#  Freeze blinded source review inputs, with independent source snippets.
#  按固定种子抽样，提取独立的调用与定义源码片段。

import random
import re
import tokenize
from collections import defaultdict
from functools import lru_cache

from capture import CACHE, OUT, PANDAS, lines, records

SEED = 804815


@lru_cache(None)
def source(file):
    with tokenize.open(PANDAS / file) as stream:
        return stream.read().splitlines()


def excerpt(file, n, above=2, below=2):
    return [
        f"{i + 1} {line}"
        for i, line in enumerate(source(file))
        if n - 1 - above <= i <= n - 1 + below
    ]


def support(f, start, n, text):
    key = re.match(r"\w+", text)
    if not key:
        return []
    name = key.group()
    pattern = re.compile(r"\b" + re.escape(name) + r"\b")
    out = []
    for i, line in enumerate(source(f)[: n - 1], 1):
        clean = line.strip()
        if not pattern.search(line):
            continue
        if i >= start and (
            i == start
            or re.match(name + r"\s*=", clean)
            or clean.startswith(("for ", "with ", "def ", "class "))
        ):
            out.append(f"{i} {clean}")
        elif clean.startswith(("import ", "from ")) or clean.rstrip(",") == name:
            out.append(f"{i} {clean}")
    return out[-4:]


def enrich(row, defs):
    edge = "source" in row
    i = row["caller"] if edge else row["caller_id"]
    f, m, q, sp = defs[i]
    refs = []
    if edge:
        t, g, k = row["target_key"]
        token = g.split(".")[-1]
        if token in ("__init__", "__new__") and "." in g:
            token = g.split(".")[-2]
        pattern = re.compile(r"\b" + re.escape(token) + r"\s*\(")
        refs = [j for j in range(sp[0], sp[2] + 1) if pattern.search(source(f)[j - 1])]
        if not refs:
            refs = [h[0][0] for h in row["possible_sites"]]
        keys = [(t, g, k)]
        if not refs:
            refs = [
                j
                for j in range(sp[0] + 1, sp[2] + 1)
                if "(" in source(f)[j - 1] and not source(f)[j - 1].lstrip().startswith("#")
            ][:8]
    else:
        refs = [row["span"][0]]
        keys = row["target_keys"]
    row["definition_source"] = [excerpt(path, n, 2, 2) for path, _, n in keys]
    row["caller_source"] = excerpt(f, sp[0], 1, 2)
    row["contexts"] = []
    for n in refs[:6]:
        text = source(f)[n - 1].strip() if edge else row["expression"]
        if edge:
            hits = re.findall(r"[\w.]*\b" + re.escape(token) + r"\s*\(", text)
            if hits:
                text = hits[-1]
        row["contexts"].append(
            dict(line=n, source=excerpt(f, n), binding=support(f, sp[0], n, text))
        )
    return row


def pick():
    rng = random.Random(SEED)
    defs = list(records(CACHE / "pandas.defs"))
    pool = defaultdict(list)
    for r in records(CACHE / "pandas.raw"):
        pool[r["category"], r["test"]].append(r)
    for j in range(1, 13):
        half = 25 if j == 12 else 15
        a, b = [pool["U" + str(j), t] for t in (False, True)]
        n = min(len(a), max(half, 2 * half - len(b)))
        for r in rng.sample(a, n) + rng.sample(b, min(len(b), 2 * half - n)):
            yield enrich(r, defs)
    pool.clear()
    for row in records(OUT / "pandas_pairs.jsonl"):
        pool[row["source"]].append(row)
    for group in ("both", "pcr", "c2"):
        for r in rng.sample(pool[group], 100 if group == "c2" else 50):
            yield enrich(r, defs)


def brief(i, r):
    edge = "source" in r
    if edge:
        result = r["target_key"][1]
        title = r["caller_key"][1].split(".")[-1]
    else:
        result = ",".join(
            s.split(".")[-2] + "." + s.split(".")[-1] for s in r["candidate_targets"]
        )
        title = r["caller_source"][1].split("def ")[-1].split(":")[0][:43]
    ctx = r["contexts"]
    hints = [b.split(" ", 1)[-1] for c in ctx[:1] for b in c["binding"][-2:]]
    call = (
        " ".join(source(r["caller_key"][0])[c["line"] - 1].strip()[:78] for c in ctx[:2])
        if edge
        else r["expression"].splitlines()[0][:63]
    )
    return f"{i} {title} {'|'.join(hints)[:80]} >{call} {result}"


if __name__ == "__main__":
    lines(CACHE / "review.jsonl", pick())
