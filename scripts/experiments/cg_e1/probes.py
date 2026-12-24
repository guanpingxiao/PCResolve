## @package scripts.experiments.cg_e1.probes
#  Check existing wildcard support and identify unsupported Code2Flow syntax.
#  观测已有通配导入能力，列出对照工具不支持的语法。

import ast
import time
import tokenize
from collections import defaultdict
from pcresolve.facts.star_imports import static_star_imports
from pcresolve.frontend.source_snapshot import ModuleIndex, FLOW_MODULES
from capture import OUT, inventory, save


def probe():
    root, _, _, files = inventory("pandas")
    modules = defaultdict(list)
    index = ModuleIndex.build([str(root / p) for p in files], (str(root),), FLOW_MODULES)
    count = 0
    for entry in index.entries:
        with tokenize.open(entry.file_path) as stream:
            tree = ast.parse(stream.read())
        modules[entry.module_name].append((entry.file_path, tree.body))
        count += sum(1 for _ in ast.walk(tree)) - 1
    data = dict(nodes=count, files=len(files))
    for limit in (1000000, count + 50000):
        start = time.perf_counter()
        facts = static_star_imports(modules, max_nodes=limit)
        data[str(limit)] = dict(
            aliases=sum(len(m) for m in facts.aliases.values()),
            pandas=facts.aliases.get("pandas", {}),
            seconds=time.perf_counter() - start,
        )
        save(OUT / "star_probe.json", data)


def unsupported():
    root, _, _, files = inventory("sklearn")
    rows = []
    for path in files:
        with tokenize.open(root / path) as stream:
            tree = ast.parse(stream.read())
        for n in ast.walk(tree):
            if isinstance(n, ast.Call) and not isinstance(
                n.func, (ast.Attribute, ast.Name, ast.Subscript, ast.Call)
            ):
                rows.append((path, n.lineno, ast.unparse(n.func)[:100]))
    save(OUT / "sklearn_c2_unsupported.json", rows)


if __name__ == "__main__":
    unsupported()
    probe()
