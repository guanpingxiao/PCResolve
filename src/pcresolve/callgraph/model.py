## @package pcresolve.callgraph.model
#  Describe a source-located call graph.
#
#
#  Keep immutable records independent of syntax trees and analysis state.
#  以不可变记录保存调用图，不保留语法树或分析状态。



from dataclasses import dataclass
from typing import Iterator, Mapping, Optional

from pcresolve.facts.program_facts import SourceSpan


## A named function or method in one source snapshot.
## 单次源码快照中的具名函数或方法。
@dataclass(frozen=True)
class Definition:
    module: str
    qualname: str
    span: SourceSpan

    ## Display the dotted name without discarding source identity.
    ## 展示点分名称，仍以源码位置区分同名定义。
    #
    #  @return Module-qualified name.
    @property
    def fqn(self) -> str:
        return self.module + '.' + self.qualname


## One candidate with its own implicit argument convention.
## 单个候选定义及其隐式首参绑定方式。
@dataclass(frozen=True)
class CallTarget:
    callee: Definition
    binding: str


## Explicit call with resolved, candidate or unresolved dispatch.
## 显式调用，区分确定目标、候选目标和未解析三种状态。
@dataclass(frozen=True)
class CallSite:
    caller: Definition
    span: SourceSpan
    targets: tuple[CallTarget, ...]
    status: str
    reason: Optional[str] = None


## An input or location gap that can affect graph coverage.
## 可能影响调用图覆盖范围的输入或位置缺口。
@dataclass(frozen=True)
class Diagnostic:
    file_path: str
    stage: str
    reason: str
    lineno: Optional[int] = None


## The complete result for a single build.
## 单次构图的全部结果。
@dataclass(frozen=True)
class CallGraph:
    definitions: tuple[Definition, ...]
    callsites: tuple[CallSite, ...]
    diagnostics: tuple[Diagnostic, ...]
    source_hashes: Mapping[str, str]

    ## Iterate candidates without materializing a second edge table.
    ## 逐项遍历候选，不重复保存边表。
    #
    #  @return Pairs of call site and target.
    def iter_edges(self) -> Iterator[tuple[CallSite, CallTarget]]:
        for site in self.callsites:
            for target in site.targets:
                yield site, target
