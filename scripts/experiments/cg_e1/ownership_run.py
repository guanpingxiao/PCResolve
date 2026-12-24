## @package scripts.experiments.cg_e1.ownership_run
#  Isolate full ownership measurements, including resource failures.
#  独立测量完整归属分析，超限时保留异常。

import shutil
import sys
import tempfile
import time
import traceback
from pathlib import Path

import psutil
from pcresolve import AnalysisLimits, ProjectAnalyzer

from capture import OUT, inventory, lines, save, read


def run(lib, subset=None):
    root, _, _, files = inventory(lib)
    assert files == read(OUT / (lib + "_input.json"))["files"]
    label = lib
    if subset:
        label += "_subset"
        files = {p: v for p, v in files.items() if p.startswith(subset)}
        assert files
    # Preserve module names for installed packages without scanning all site-packages.
    # 在隔离目录中保持包路径，避免扩大扫描范围。
    with tempfile.TemporaryDirectory() as folder:
        tree = Path(folder)
        for name in files:
            dst = tree / name
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root / name, dst)
        proc = psutil.Process()
        start = time.perf_counter()
        meta = dict(expected=len(files), subset=subset, initial_rss=proc.memory_info().rss)
        try:
            project = ProjectAnalyzer(
                str(tree), analysis_limits=AnalysisLimits(max_seconds=1200, max_memory_mb=4608)
            ).analyze()
        except Exception:
            meta["error"] = traceback.format_exc()
            raise
        finally:
            meta["seconds"] = time.perf_counter() - start
            meta["peak_bytes"] = proc.memory_info().peak_wset
            save(OUT / (label + "_ownership_run.json"), meta)
        seen = {Path(f.file_path).relative_to(tree).as_posix() for f in project.files}
        meta.update(
            stats=project.stats,
            calls=len(project.all_api_calls),
            missing=sorted(set(files) - seen),
            extra=sorted(seen - set(files)),
            diagnostics=[str(x) for x in project.diagnostics],
        )
        save(OUT / (label + "_ownership_run.json"), meta)
        lines(
            OUT / "cache" / (label + ".owners"),
            (
                dict(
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
                for c in project.all_api_calls
                if c.file_path
            ),
        )


if __name__ == "__main__":
    run(*sys.argv[1:])
