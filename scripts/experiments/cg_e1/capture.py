## @package scripts.experiments.cg_e1.capture
#  Reproduce native results and retain immutable source identities.
#  复现原生结果并保留源码身份。

import hashlib
import json
import platform
import time
from collections import Counter
from importlib.metadata import distribution
from pathlib import Path

from pcresolve import CallGraphAnalyzer

OUT = Path("reports/cg-e1")
CACHE = OUT / "cache"
PREVIOUS = Path("reports/callgraph-804815f/files.sha256")
PANDAS = Path("../sources/pandas-0.21.0").resolve()
BASE = "4ecf5b5cd96d9098e34b7ad02f63ec3df1c6e0f9"
EXPECTED = (589, 17065, 136159, 28334, 1066, 106759, 30510)
LIBRARIES = {
    "pandas": "pandas",
    "requests": "requests",
    "flask": "Flask",
    "sklearn": "scikit-learn",
}


def save(path, data):
    path.parent.mkdir(exist_ok=True, parents=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf8")


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def lines(path, rows):
    with path.open("w", encoding="utf8") as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=False) + "\n")


def records(path):
    with path.open(encoding="utf8") as stream:
        for line in stream:
            yield json.loads(line)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def is_test(path):
    return bool({"tests", "test"} & set(Path(path).parts[:-1]))


def locate(lib):
    if lib == "pandas":
        return PANDAS, PANDAS, "0.21.0"
    dist = distribution(LIBRARIES[lib])
    folder = Path(dist.locate_file(lib)).resolve()
    return folder.parent, folder, dist.version


def inventory(lib):
    root, folder, version = locate(lib)
    files = {p.relative_to(root).as_posix(): digest(p) for p in sorted(folder.rglob("*.py"))}
    if lib == "pandas":
        expected = {s[66:]: s[:64] for s in PREVIOUS.read_text().splitlines()}
        if files != expected:
            raise ValueError("pandas file set or bytes changed")
    return root, folder, version, files


def metrics(files, defs, sites, failures):
    counts = Counter(row[2] for row in sites)
    return dict(
        files=len(files),
        definitions=len(defs),
        callsites=len(sites),
        resolved=counts["resolved"],
        ambiguous=counts["ambiguous"],
        unresolved=counts["unresolved"],
        edges=sum(len(s[4]) for s in sites),
        diagnostics=failures,
    )


def capture(lib):
    root, folder, version, files = inventory(lib)
    start = time.perf_counter()
    graph = CallGraphAnalyzer(root, source_files=sorted(files)).build()
    elapsed = time.perf_counter() - start
    ids = {d: i for i, d in enumerate(graph.definitions)}
    defs = [[d.span.file_path, d.module, d.qualname, d.span.coordinates] for d in ids]
    sites = [
        [
            ids[s.caller],
            s.span.coordinates,
            s.status,
            s.reason,
            [[ids[t.callee], t.binding] for t in s.targets],
        ]
        for s in graph.callsites
    ]
    results = {}
    for group in ("all", "test", "non_test"):
        paths = {p for p in files if group == "all" or is_test(p) == (group == "test")}
        results[group] = metrics(
            paths,
            [d for d in defs if d[0] in paths],
            [s for s in sites if defs[s[0]][0] in paths],
            [vars(e) for e in graph.diagnostics if e.file_path in paths],
        )
    if lib == "pandas" and (tuple(results["all"].values())[:7] != EXPECTED or graph.diagnostics):
        raise ValueError(results)
    manifest = dict(
        root=str(root),
        folder=str(folder),
        version=version,
        files=files,
        decoded_sha256=dict(graph.source_hashes),
        seconds=elapsed,
        python=platform.python_version(),
        baseline=BASE,
        metrics=results,
    )
    save(OUT / (lib + "_input.json"), manifest)
    CACHE.mkdir(exist_ok=True)
    lines(CACHE / (lib + ".defs"), defs)
    lines(CACHE / (lib + ".sites"), sites)
    if lib == "pandas":
        save(OUT / "baseline_metrics.json", results)


if __name__ == "__main__":
    import sys

    for library in sys.argv[1:] or LIBRARIES:
        capture(library)
