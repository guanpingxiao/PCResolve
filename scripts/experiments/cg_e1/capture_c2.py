## @package scripts.experiments.cg_e1.capture_c2
#  Preserve hierarchy from Code2Flow before serializing edges.
#  保存 Code2Flow 的定义层次及原始边。

import logging
import sys
import time
from importlib.metadata import version

from capture import OUT, CACHE, inventory, lines, save, read


def run(lib):
    from code2flow.engine import map_it

    if version("code2flow") != "2.5.1":
        raise ValueError("Need Code2Flow 2.5.1")
    root, _, _, files = inventory(lib)
    if read(OUT / (lib + "_input.json"))["files"] != files:
        raise ValueError("Unequal inputs")
    paths = sorted(root / path for path in files)
    start = time.perf_counter()
    groups, nodes, edges = map_it(list(map(str, paths)), "py", True, [], [], [], [], False, None)
    assert len(groups) == len(paths)
    origins = {id(g): p.relative_to(root).as_posix() for g, p in zip(groups, paths)}
    ids = {id(n): i for i, n in enumerate(nodes)}
    defs = []
    for node in nodes:
        names = [node.token]
        parent = node.parent
        while parent.parent:
            names.insert(0, parent.token)
            parent = parent.parent
        defs.append([origins[id(parent)], ".".join(names), node.line_number])
    lines(CACHE / (lib + ".nodes"), defs)
    lines(CACHE / (lib + ".edges"), ([ids[id(e.node0)], ids[id(e.node1)]] for e in edges))
    save(
        OUT / (lib + "_c2.json"),
        dict(
            version=version("code2flow"),
            files=len(files),
            seconds=time.perf_counter() - start,
            nodes=len(nodes),
            edges=len(edges),
        ),
    )


if __name__ == "__main__":
    logging.disable(logging.WARNING)
    for name in sys.argv[1:] or ["pandas"]:
        run(name)
