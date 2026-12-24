## @package pcresolve.callgraph.analyzer
#  Build a lightweight graph from one source snapshot.
#
#
#  Validate paths, retain input diagnostics and coordinate the two analysis passes.
#  校验路径、保留输入诊断并编排收集和解析两阶段。



import os
from pathlib import Path
from types import MappingProxyType

from pcresolve.frontend.source_snapshot import (
    FLOW_MODULES, ModuleIndex, SourceReadPolicy, SourceStore,
)
from pcresolve.runtime.limits import AnalysisBudget, AnalysisLimits

from .collect import Collection, Scope
from .model import CallGraph, Diagnostic
from .resolve import Resolver, source_key


_SOURCE = SourceReadPolicy('tokenize', legacy_keyword_attributes=True,
                           capture_parser_recursion=True)


## Scan all Python files without following directory links.
## 扫描所有 Python 文件，不跟随目录链接。
#
#  @param root Project directory.
#  @param diagnostics File discovery failures.
#  @param budget Shared build budget.
#  @return Discovered paths.
def _scan(root, diagnostics, budget):
    pending = [root]
    while pending:
        directory = pending.pop()
        try:
            with os.scandir(directory) as entries:
                for entry in entries:
                    budget.checkpoint()
                    path = Path(entry.path)
                    try:
                        if entry.is_dir(follow_symlinks=False):
                            if not getattr(path, 'is_junction', lambda: False)():
                                pending.append(path)
                        elif path.suffix == '.py' and entry.is_file():
                            yield path
                    except OSError as error:
                        diagnostics.append(Diagnostic(path.relative_to(root).as_posix(),
                                                      'scan', str(error)))
        except OSError as error:
            diagnostics.append(Diagnostic(directory.relative_to(root).as_posix(),
                                          'scan', str(error)))


## Analyze explicit calls in named function and method bodies.
## 分析具名函数和方法体内的显式调用。
class CallGraphAnalyzer:
    ## Configure a reusable builder without caching source contents.
    ## 配置可复用的构图器，不缓存源文件内容。
    #
    #  @param project_root Base directory for inputs and reported paths.
    #  @param source_files Exact file selection, or None for discovery.
    #  @param import_roots Ordered module roots, relative to the project or absolute.
    #  @param limits Optional cooperative resource limits.
    #  @return None
    def __init__(self, project_root, *, source_files=None, import_roots=None, limits=None):
        self.root = Path(project_root).resolve()
        self.files = None if source_files is None else tuple(source_files)
        roots = (self.root,) if import_roots is None else import_roots
        self.roots = tuple((self.root / path).resolve() for path in roots)
        self.limits = limits or AnalysisLimits()

    ## Normalize and validate the exact input set before reading any source.
    ## 读取源码前规范化并校验输入集合。
    #
    #  @param diagnostics Discovery failures.
    #  @param budget Shared build budget.
    #  @return Absolute paths mapped to project-relative names.
    def _paths(self, diagnostics, budget):
        if not self.root.is_dir():
            raise ValueError(f'Invalid project root: {self.root}')
        files = _scan(self.root, diagnostics, budget) if self.files is None else self.files
        paths = {}
        for item in files:
            budget.checkpoint()
            path = (self.root / item).resolve()
            if not path.is_relative_to(self.root):
                raise ValueError(f'Source outside project: {path}')
            if not any(root in path.parents for root in self.roots):
                raise ValueError(f'No import root covers {path}')
            paths[str(path)] = path.relative_to(self.root).as_posix()
        return dict(sorted(paths.items(), key=lambda pair: pair[1]))

    ## Collect every module entry, including conflicting names and failed files.
    ## 收集所有模块记录，包括重名模块和失败文件。
    #
    #  @param data Build-local collection.
    #  @param budget Shared build budget.
    #  @return Decoded source hashes for valid files.
    def _collect(self, data, budget):
        paths = self._paths(data.diagnostics, budget)
        modules = ModuleIndex.build(paths, tuple(map(str, self.roots)), FLOW_MODULES)
        store = SourceStore()
        hashes, seen = {}, {}
        for entry in modules.entries:
            budget.checkpoint()
            path = paths[entry.file_path]
            seen.setdefault(entry.module_name, []).append(path)
            # Each snapshot replaces the store's cache. Keep only the syntax needed by resolution.
            # 每次快照替换缓存，收集后只需保留解析所需的语法节点。
            snapshot = store.snapshot((entry.file_path,), _SOURCE, budget)
            doc = snapshot.documents[entry.file_path]
            if doc.error:
                # Keep failed duplicate modules visible to qualified lookup.
                # 保留失败的重名模块，避免其他文件成为虚假的唯一解。
                name = entry.module_name
                data.modules.setdefault(name, []).append(Scope(name))
                data.diagnostics.append(Diagnostic(path, doc.error_stage, str(doc.error),
                                                   getattr(doc.error, 'lineno', None)))
                continue
            hashes[path] = doc.sha256
            data.collect(doc.tree, entry, path, budget)
        for module, files in seen.items():
            if len(files) > 1:
                for path in files:
                    data.diagnostics.append(Diagnostic(path, 'module_conflict', module))
        return MappingProxyType(hashes)

    ## Resolve one fresh snapshot, propagating budget failures to the caller.
    ## 解析一次新快照，预算超限时向调用者抛出异常。
    #
    #  @return Immutable source-located graph.
    def build(self) -> CallGraph:
        budget = AnalysisBudget(self.limits)
        data = Collection()
        hashes = self._collect(data, budget)
        resolver = Resolver(data, budget)
        sites = []
        for pending in data.calls:
            budget.checkpoint()
            sites.append(resolver.resolve(pending))
        definitions = (r.payload for r in resolver.index.records_for())
        diagnostics = sorted(data.diagnostics, key=lambda d: (d.file_path, d.lineno or 0,
                                                              d.stage, d.reason))
        graph = CallGraph(tuple(sorted(definitions, key=source_key)),
                          tuple(sorted(sites, key=source_key)), tuple(diagnostics), hashes)
        budget.checkpoint(force=True)
        return graph
