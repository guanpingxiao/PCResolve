## @package scripts.experiments.cg_e1.control
#  Measure the lightweight build and a project-context ablation.
#  独立测量构图和分片缺失跨文件信息的影响。

import gc
import shutil
import tempfile
import time
from pathlib import Path

import psutil
from pcresolve import ProjectAnalyzer

from capture import CACHE, OUT, CallGraphAnalyzer, inventory, lines, save, read


def measure():
    root, _, _, files = inventory("pandas")
    proc = psutil.Process()
    start = time.perf_counter()
    graph = CallGraphAnalyzer(root, source_files=sorted(files)).build()
    save(
        OUT / "pandas_build_run.json",
        dict(
            seconds=time.perf_counter() - start,
            peak_bytes=proc.memory_info().peak_wset,
            calls=len(graph.callsites),
        ),
    )


def batch():
    root, _, _, files = inventory("pandas")
    assert files == read(OUT / "pandas_input.json")["files"]
    chunks = []
    group = []
    size = 0
    for p in sorted(files):
        if size > 420000:
            chunks.append(group)
            group = []
            size = 0
        group.append(p)
        size += (root / p).stat().st_size
    chunks.append(group)
    proc = psutil.Process()
    meta = dict(expected=len(files), subset="disjoint sorted chunks", batches=[])
    start = time.perf_counter()

    def emit():
        for group in chunks:
            with tempfile.TemporaryDirectory() as folder:
                tree = Path(folder)
                for p in group:
                    dst = tree / p
                    dst.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(root / p, dst)
                project = ProjectAnalyzer(str(tree)).analyze()
                seen = {Path(f.file_path).relative_to(tree).as_posix() for f in project.files}
                meta["batches"].append(
                    dict(
                        files=group,
                        missing=sorted(set(group) - seen),
                        stats=project.stats,
                        calls=len(project.all_api_calls),
                        diagnostics=[str(d) for d in project.diagnostics],
                    )
                )
                for c in project.all_api_calls:
                    if c.file_path:
                        yield dict(
                            file=Path(c.file_path).relative_to(tree).as_posix(),
                            span=[c.lineno, c.col_offset, c.end_lineno, c.end_col_offset],
                            top_library=c.top_library,
                            reason=c.reason,
                            confidence=c.confidence,
                            alternatives=c.alternatives,
                            base_symbol=c.base_symbol,
                            resolved_func=c.resolved_func,
                            chain=c.chain,
                        )
                del project
                gc.collect()
                meta.update(
                    seconds=time.perf_counter() - start, peak_bytes=proc.memory_info().peak_wset
                )
                save(OUT / "pandas_chunks_ownership_run.json", meta)

    lines(CACHE / "pandas_chunks.owners", emit())


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["batch"]:
        batch()
    else:
        measure()
