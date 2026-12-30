# Experimental value-flow API

The `flow-0.2` contract is experimental. It is separate from the stable
ownership output. `FlowAnalyzer` does not execute analyzed code or import its
dependencies. Value-flow analysis does not change ownership classification or
its JSON contract. The reviewed regression scope and current results are in
[Validation](validation.md#value-flow-regression-matrix).

Ownership and value flow share internal source-span and signature facts, pure
binding helpers, and source snapshot / module-index infrastructure. They retain
separate propagation policies and result contracts. The
[shared fact layer](architecture.md#shared-fact-layer) defines the common
dependency boundary; adapter-specific uncertainty and policy stay on their
respective sides.

`flow-0.2` call IDs use complete source ranges. Calls can also contain effect
records, variadic element paths, generator-summary markers, and trusted
parameter-shape provenance.

For navigation:

- [Example and expansion](#complete-example-pandas-0210-to_datetime)
- [Snapshot obligations](#consumer-snapshot-obligations)
- [Supported subset and boundaries](#current-supported-subset-and-boundaries)
- [Constructor fields and recursive queries](#constructor-fields-containers-and-recursive-return-queries)
- [Trusted return summaries](#optional-trusted-return-summaries) and [parameter shapes](#optional-trusted-parameter-shapes)
- [Source updates and resource limits](#source-updates-and-resource-limits)

```python
from pcresolve import FlowAnalyzer, FunctionRef

analyzer = FlowAnalyzer(project_root="/sources/pandas")
entry = FunctionRef(module="pandas.core.tools.datetimes",
                    qualname="to_datetime")
result = analyzer.analyze(entry, max_depth=1)
call = result.find_calls(callee_name="_assemble_from_unit_mappings")[0]
details = result.describe_call_flow(call.id)
expanded = analyzer.expand(result, call.id, additional_depth=1)
payload = expanded.to_dict()
```

Alternatively, supply `source_files=[...]` and `import_roots=[...]`.
Import roots interpret module names; they do not add files. Project input uses
the existing scanner. Inputs record absolute paths and SHA-256 source hashes.
`add_files()` affects subsequent `analyze()` calls. Expansion rejects changed
source sets; rerun analysis after adding or editing files.

## Target Python version

When the analyzed environment's Python version is known, pass it explicitly:

```python
analyzer = FlowAnalyzer(project_root="/sources/project",
                        target_python_version=(3, 8, 18))
```

The value must be `None` (the default) or a tuple of three nonnegative integers
`(major, minor, micro)`; other values raise `ValueError`. The analyzer does not
infer the target version from the interpreter running PCResolve. With `None`,
version-dependent branches remain unresolved by this rule.

For source binding proofs, the version can select a branch of a direct
`sys.version_info[:N]` comparison with an integer tuple, where `N` is between
0 and 3. Supported operators are `==`, `!=`, `<`, `<=`, `>` and `>=`.
Unsupported conditions and explicitly uncertain `sys` bindings remain
unresolved. As with other source binding proofs, this assumes no unmodeled
indirect module mutation or external monkeypatching; it does not prove that
star imports cannot affect the binding. This setting is a Python API option;
the value-flow CLI does not currently expose it. Consumers caching results
should include the target version in their analysis configuration.

## Consumer snapshot obligations

`FlowAnalysis` is immutable by convention, including its nested lists and
dictionaries. Consumers must not put query-specific labels, budgets or
decisions into a cached analysis. `expand()` returns a separate analysis;
retain the parent snapshot and the selected call identity when caching that
result. Incoming receiver/callable contexts belong to the parent analysis and
must not be replaced by a cache keyed only by callee name.

Admission checks should compare `schema_version`, available fields and their
shapes, `inputs.source_files`, `inputs.import_roots` and `inputs.sha256` with
the consumer's fixed source/configuration. SHA-256 values describe decoded
source text from the source store; consumers guarding raw file changes should
also retain byte hashes. Rebuild the source index after a relevant source edit.
Field presence establishes representation, not semantic completeness. Source
candidates, incomplete bindings, unsupported effects and exhausted budgets
retain their boundaries. No empty source/path collection is a no-flow proof.

These obligations do not add fields or change the experimental schema, and
do not affect the separate stable ownership output.

Source module-callable lookup also checks visible `global` rebinding in nested
function and class scopes, including method bodies. A declaration paired with
assignment, deletion, an imported/defined name, exception-handler binding or
definition-time assignment prevents selecting the previous module definition.
The uncertainty boundary `module_callable_binding_unconfirmed` retains the
nominal definition and declaration witnesses without making them usable call
targets. Read-only declarations and unrelated local writes do not invalidate
that module binding. This is a source-wide may-write check, not a proof that the
write executes or that a particular replacement is called.
Definition queries retain their lexical body facts but attach the same uncertainty
with `lookup_scope="module_entry"` when the public module name (including a
class prefix) may be rebound. A consumer querying a public API must not equate
that source definition with the current exported callable. A separately proved
captured-function alias retains its own origin evidence instead.
`inputs.module_global_rebindings` lists the same may-write declarations for all
modules in the source snapshot, with module/name, source spans and hashes. It
lets a consumer check the requested public class prefix or reexport separately
from an inherited implementation's owner. This table does not establish module
initialization, whole-object integrity, execution of a write or a replacement's
runtime value.

## Finite-key mapping remainders

`calls[*].effects` may contain `kind="mapping_remainder"` for a bounded source
helper operating on one fresh, unescaped builtin dictionary. The record separates
the identity of that object from the provenance of its current entries.
`excluded_paths` lists the finite string keys possibly written or removed.
Only input entries outside those keys retain their original dependency roots.
Values at the listed keys remain unknown; the record never proves their absence
and does not summarize all effects of the helper.

The effect records `operation="preserve_unaffected_keys"`, `status="bounded"`,
`completion="normal_return"`, `value_completeness="unaffected_keys_only"`, the
exact call/binding/function/object, source evidence, conditions and assumptions.
`return_path=[]` selects the returned dictionary; `[i]` selects one fixed tuple
slot; `null` does not claim an alias return. Finite literal sequence alternatives
retain their provenance in `finite_sequence_sources`; their conservative union
may exclude more keys than a single runtime path touches.

Supported source forms include ordinary aliases, finite string-key writes and
removals, bounded conditions and finite-key iteration, including builtin `zip`
whose first iterable supplies the known keys. Unrelated calls may raise; the
record describes only normal continuation and assumes source bindings hold,
without external monkeypatch/import hooks or reflective access to frame locals.
Unknown aliases, escaping or captured dictionaries, unknown receiver shapes,
arbitrary key writes, clear/rebuild operations, modified sequences, generators,
unknown tuple projections and exhausted proof budgets retain boundaries.

`mapping_values_partial` preserves the fact that affected keys are incomplete.
Partial object endpoints repeat `value_completeness="unaffected_keys_only"`.
Consumers may follow the unchanged open remainder using its current sources;
they must not restore old input values through object identity or use this
record to infer a selected affected argument's disposition. This additive
experimental representation leaves stable ownership output unchanged.

## Complete example: pandas 0.21.0 `to_datetime`

### Command line

Analyze the entry's direct calls using the whole checkout as available source:

```bash
pcresolve C:/sources/pandas-0.21.0 --value-flow --entry pandas.core.tools.datetimes:to_datetime --depth 1
```

Write the complete experimental flow JSON to a UTF-8 file:

```bash
pcresolve C:/sources/pandas-0.21.0 --value-flow --entry pandas.core.tools.datetimes:to_datetime --depth 1 --json --output datetime-flow.json
```

Limit available source to the single definition file:

```bash
pcresolve C:/sources/pandas-0.21.0/pandas/core/tools/datetimes.py --value-flow --import-root C:/sources/pandas-0.21.0 --entry pandas.core.tools.datetimes:to_datetime --depth 1 --json --output datetime-flow.json
```

`python -m pcresolve` is equivalent to `pcresolve`. Paths are relative to the
current working directory unless absolute. The positional input accepts one
project directory or one `.py`/`.pyi` file. Use repeated `--source-file`
options instead when selecting multiple explicit files; they cannot be mixed
with a positional path or `--stdin`. `--import-root` is repeatable and controls
module naming only. With a selected file and no import root, the module name
defaults to the file's basename.

| Option | Meaning |
|--------|---------|
| positional `PATH` | One project directory or one `.py`/`.pyi` source file |
| `--value-flow` | Select experimental flow analysis instead of ownership |
| `--entry MODULE:QUALNAME` | Required entry; nested qualnames use dots |
| `--source-file PATH` | Explicit source file; repeat instead of positional `PATH` |
| `--import-root PATH` | Module mapping root; repeat without adding sources |
| `--depth N` | Call-edge depth, default 1 |
| `--max-functions N` | Function / source-class receiver summary budget, default 500 |
| `--max-call-contexts N` | Evaluated call-site/context budget, default 2000 |
| `--json` | Emit `FlowAnalysis.to_dict()`, including evidence and boundaries |
| `--output PATH` | Write the selected text/JSON format to a UTF-8 file instead of stdout |
| `--stdin` | Read the single positional input path from stdin |

Output files are overwritten; their parent directory must already exist.
Without `--json`, the CLI prints per-call parameter flows, return-flow evidence,
and boundaries. Empty flow lists are not proofs of absence. A successful partial
analysis exits 0; invalid arguments, missing explicit files, unresolved entry
selection, and output errors exit 2. Individual parse failures remain recorded
analysis boundaries when the entry can still be analyzed.

`--stdin` can supply the project directory or one source file. It conflicts
with a positional path and with `--source-file`. Ownership-specific display and
explain options are not supported in flow mode. Existing commands without
`--value-flow` keep their ownership output. Selected incremental expansion,
trusted return summaries, and composed parameter queries currently use the
Python API; the CLI performs a single analysis at the requested depth.

For a method, put the class-qualified name after the colon. For example, from
this repository root:

```bash
pcresolve src --value-flow --entry pcresolve.ownership.resolve.project_source_tracing:ProjectSourceTracingMixin.trace_symbol --depth 1
```

The module name is derived from the supplied project/import root, so `src` maps
`src/pcresolve/ownership/resolve/project_source_tracing.py` to `pcresolve.ownership.resolve.project_source_tracing`. The spelling must match
the definition exactly; `trace_symble` and a module name such as `cross_file`
do not select that method.

### Python API

This example analyzes the call from `to_datetime` to
`_assemble_from_unit_mappings` in
`pandas/core/tools/datetimes.py`. Use the **v0.21.0** source checkout: other
versions may have different function names, signatures, and control flow.
No pandas installation or pandas runtime dependencies are required. Install
the current PCResolve checkout with `python -m pip install -e .` first.

The questions are:

1. Which entry parameters reach the helper's arguments and formal parameters?
2. Does this particular helper call's result reach an entry return statement?
3. What additional facts become available when the helper body is expanded?

Save the following as `analyze_datetime_flow.py`. The default input is only
`datetimes.py`, which contains both definitions. Pass `--whole-project` to make
the entire checkout available for target and signature resolution.

```python
import argparse
import json
from pathlib import Path

from pcresolve import FlowAnalyzer, FunctionRef


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("project_root", type=Path)
    parser.add_argument("--whole-project", action="store_true")
    parser.add_argument("--output", type=Path, default=Path("datetime-flow.json"))
    args = parser.parse_args()
    root = args.project_root.resolve()
    source = root / "pandas/core/tools/datetimes.py"
    if not source.is_file():
        parser.error("Expected pandas/core/tools/datetimes.py under project_root")

    if args.whole_project:
        analyzer = FlowAnalyzer(project_root=root)
    else:
        analyzer = FlowAnalyzer(source_files=[source], import_roots=[root])

    entry = FunctionRef(
        module="pandas.core.tools.datetimes",
        qualname="to_datetime",
    )
    initial = analyzer.analyze(
        entry, max_depth=1, max_functions=500, max_call_contexts=2000,
    )
    matches = initial.find_calls(
        caller=entry, callee_name="_assemble_from_unit_mappings",
    )
    if len(matches) != 1:
        raise RuntimeError(
            "Expected one helper call; check the source version and boundaries: "
            + json.dumps(initial.boundaries, ensure_ascii=False)
        )
    call = matches[0]
    details = initial.describe_call_flow(call.id)
    print("Call site:", call.id)
    print("Target:", details["target"])
    print("Parameter bindings:")
    print(json.dumps(details["parameter_bindings"], ensure_ascii=False, indent=2))
    print("Parameter flow roots:", sorted({
        (flow["source_parameter"], flow["target_parameter"], flow["relation"])
        for flow in details["parameter_flows"]
    }))
    print("Helper result -> entry return paths:", len(details["return_flows"]))

    # Enter this exact helper call, not every call from to_datetime.
    expanded = analyzer.expand(initial, call.id, additional_depth=1)
    if call.target is not None:
        print("Collected direct calls inside the helper:")
        for child in expanded.find_calls(caller=call.target):
            print(" ", child.id, child.callee_name)

    # This is a different question: does entry.arg reach entry.return through
    # the available summaries? A found path may bypass the helper entirely.
    parameter_trace = expanded.trace_parameter("arg")
    print("Entry arg -> entry return status:", parameter_trace["status"])
    print("Boundary reasons:", sorted({b["reason"] for b in expanded.boundaries}))

    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps({
        "initial_call": details,
        "analysis": expanded.to_dict(),
        "entry_parameter_trace": parameter_trace,
    }, ensure_ascii=False, indent=2), encoding="utf-8")
    print("Saved:", args.output.resolve())


if __name__ == "__main__":
    main()
```

Run from a terminal, replacing the checkout path:

```bash
python analyze_datetime_flow.py C:/sources/pandas-0.21.0
python analyze_datetime_flow.py C:/sources/pandas-0.21.0 --whole-project --output results/datetime-flow.json
```

### Interpreting the output

For the single-file v0.21.0 input, the current implementation finds one helper
call with these bindings (unrelated fields omitted):

```json
[
  {"argument": {"position": 0}, "parameter": "arg", "status": "exact"},
  {"argument": {"keyword": "errors"}, "parameter": "errors", "status": "exact"}
]
```

The verified parameter-flow roots are `arg -> arg` (direct and derived) and
`errors -> errors` (direct). The origin-adjustment try blocks now preserve
derived dependencies. One helper-result-to-entry-return path is retained.
This establishes conditional dependencies, not that every execution reaches
the helper or that all possible runtime paths are feasible.

| JSON field | Meaning in this example |
|------------|-------------------------|
| `initial_call.id` | Opaque call-site identifier using the complete source range; not a function identifier |
| `initial_call.target` | Helper definition, including module, file, and line |
| `parameter_bindings` | Call argument slots mapped to helper formal parameters |
| `parameter_flows` | Entry parameter roots reaching those argument slots |
| `argument_flows` | All tracked roots reaching argument slots, including other call results |
| `capture_bindings` | Call-time bindings of enclosing variables read by a nested function |
| `return_flows` | This call's result reaching a return in `to_datetime` |
| `effects` | Exact supported writes through parameters or nonlocal captures |
| `target_candidates` | Bounded source-level call targets when receiver evidence admits one or more alternatives |
| `receiver_type_evidence` | Field/constructor, accessor-return, and both call-site evidence for a chained receiver |
| `binding_status` / `binding_issues` | Complete binding facts, including missing required and duplicate bindings |
| `functions[*].mapping_effects` | Element-specific mapping observations and mutations |
| `evidence` | Ordered source snippets with file and start/end positions |
| `conditions` | Collected syntactic branch conditions, not feasibility proofs |
| `analysis.functions` | Function summaries actually generated |
| `analysis.inputs` | Available files, source hashes, roots, and initial depth |
| `analysis.boundaries` | Missing targets, cutoffs, and unsupported constructs |
| `entry_parameter_trace` | Composition of entry-parameter-to-entry-return paths |

Capture bindings can include separately materialized `current_sources` and an
exact `container_binding` with shape, object source, unknown-content status,
evidence and call-time conditions. Explicit expansion can model a captured open
builtin dict/list/tuple using symbolic capture roots when its current contents
and shape are proven. It does not restore contents after clearing or infer an
open variadic space from a finite captured mapping. Raw `sources` remain for
existing consumers. Named nested functions can relay free variables through
intermediate scopes; local and global declarations block those captures.
Unknown capture state and unsupported effects retain boundaries; returned
closures still require a separate execution context.
The capture snapshot is taken after argument evaluation. Unmodeled nonlocal
binding writes invalidate later captured state and record
`capture_binding_write_unmodeled`; a lexical cell name does not preserve its
previous contents through an unproved write.
Captured aliases with matching object source and shape share one symbolic
container during expansion; distinct copied objects remain independent.

Definitions inside statement blocks retain their lexical owner, including class
methods declared inside exception handlers. Explicit source selection does not
confirm runtime activation: `conditional_definition_unconfirmed` records the
enclosing branch/handler conditions. Literal branch conditions also travel with
call and return dependencies, so consumers can reject source-inactive paths.
Duplicate definitions remain ambiguous without an exact file/line selector.

Bounded mapping effect summaries can compose unused direct same-module helper
calls with stable undecorated source targets and exact ordinary-name arguments.
The complete nested summary is remapped to the caller's parameter aliases;
finite-key sequences still require literal binding before effects are applied.
Returned argument identity can survive these complete normal-return effects.
Extra unsupported statements, shadowed functions, unknown keys and recursion
retain boundaries; composition is limited to 16 source calls and existing query
budgets. This is not a general effect interpreter or purity assumption.

The distinction between the last two flow queries matters: proving that the
helper's **result** is returned does not prove that the helper's **input** flows
into its result. That requires its body summary or an explicit trusted contract.
The four `_convert_listlike` calls now resolve to the nested function, with
separate explicit-argument and closure bindings. The `Series` call exposes the
inner call result in `argument_flows` for position 0; this alone does not prove
that `Series` preserves that input in its result. The helper analysis can remain
partial at unresolved external calls and other explicit boundaries, so
expansion does **not** necessarily establish every runtime flow path inside it.
Loops are modeled with the bounded fixed point described below; convergence
covers the modeled dependencies rather than path feasibility or arbitrary heap
effects. Do not interpret the printed child-call list as a proof that every
listed call executes.

The example's `trace_parameter("arg")` can report `flow_found` through the
entry's direct `result = arg` branch. This does not establish propagation
through the helper: inspect each path's `call_context` and evidence before
attributing it to the selected call.

### Source scope and further expansion

Both definitions in this example are already available in single-file mode.
For other callees, supplying the project can resolve additional Python
definitions, but cannot remove unsupported-language or external-library
boundaries. Whole-project mode currently parses/indexes available files before
generating reachable flow summaries; it can cost more than single-file mode.
Repeated analyses on the same `FlowAnalyzer` reuse unchanged source indexes.
By default, each query checks current file contents. Each analysis starts
with fresh propagation state and budgets, even when the index is reused.

For a batch of queries over stable primary sources, pass the keyword-only
option `fixed_snapshot=True` when creating the analyzer.

```python
analyzer = FlowAnalyzer(source_files=files, import_roots=roots, fixed_snapshot=True)
for entry in entries:
    result = analyzer.analyze(entry, max_depth=1)
```

The first query builds the index lazily. Subsequent queries can reuse that
primary snapshot while the file set, ordered roots and read policy stay the
same. Adding new files invalidates reuse. Failed reads are retried.
Cooperative limits (`analysis_limits`) retain normal refresh and work accounting.
Depth, function and call-context limits still apply to each query.

Use one analyzer per source version and batch. With this option, edits,
deletions and replacements at the same path can go unnoticed. Verify inputs
before and after the batch if needed and discard the results if they changed.
Keep the default (`fixed_snapshot=False`) for live edits. There is no atomic
filesystem snapshot or automatic end-of-batch check. Independent probes and
supporting-source validation continue to read their inputs as required.

Consumers preparing source syntax before value-flow analysis may explicitly pass
a run-local `pcresolve.frontend.source_snapshot.SourceStore` as `source_store=store` to
`FlowAnalyzer`. `store.read_document(path, SourceReadPolicy(...))` reads one
document without discovering or selecting additional analysis files. The
`'tokenize'` encoding policy honors Python source encoding declarations; flow
continues to read UTF-8-sig, and only compatible, unchanged decoded documents
reuse their ASTs. Every read checks content, including when the AST is cached.
ASTs are read-only by convention. The store contains no flow summaries, receiver
state or compatibility conclusions, and sharing it never expands source scope
or bypasses analysis budgets. Stores are local to a synchronous run, not a
process-global or concurrent mutation API.

To make additional files available in explicit-file mode:

```python
analyzer.add_files([root / "path/to/additional_definition.py"])
initial = analyzer.analyze(entry, max_depth=1)  # obtain a new snapshot
# Find the call again in initial before expanding it.
```

Replace the placeholder with an actual definition or re-export file. Do not
expand an old snapshot after changing the source set. To expand every available
direct target instead of one selected call, use
`analyzer.analyze(entry, max_depth=2)`. The original `initial` snapshot is not
mutated by `expand`. Each selected expansion currently uses the default budgets
of 500 summaries and 2,000 call sites; it does not inherit custom budgets from
the initial call. `inputs.max_depth` records the initial analysis depth, not
the maximum depth after selected expansions.

For downstream type-change analysis, use these facts to locate candidate
propagation paths, then apply your own type/conversion rules. Value dependence
is not proof of a type change. Missing paths or empty lists are not negative
proofs when boundaries remain. Inspect `effects` and `mutation_flows` before
following a mutable value across a resolved call.

## Depth and identity

Depth one summarizes the entry body, including its direct calls and available
callee signatures. Depth two also summarizes their bodies. `expand` starts at
the selected call target and analyzes the requested number of layers below it.
Ordinary function summaries are shared; classmethod and `__new__` summaries
also retain a source-proven class receiver context. Call-result substitution
retains call-site identity. Call IDs are opaque identifiers built from the complete source range
and are stable only for unchanged source snapshots. Function selectors may
include a definition line to resolve
duplicate definitions.

Bounded class-return proofs may inspect available factory bodies even at depth
one, without adding those bodies to the public expanded graph. These proofs
have separate limits within the supplied function/call budgets, a maximum
proof-stack depth of eight, and explicit recursion/budget boundaries. Ordinary
parameter-to-return composition still uses only public expanded summaries.

## Facts

Each call provides its caller, syntactic spelling, resolved target when known,
argument-to-parameter bindings, argument sources, parameter flows, and result
flows to the caller's return statements. Defaults are separate bindings, not
fabricated arguments. Return summaries retain parameter and call-result roots.
`trace_parameter(name)` composes expanded parameter-to-return summaries and
returns evidence paths with exact call contexts. It never assumes every input
of an opaque call flows to its output.

Evidence contains source snippets and start/end positions. Conditional branches
are recorded as condition references. Relations distinguish direct transfer,
derived values, and container inclusion. Conditions are syntactic evidence,
not runtime path-feasibility proofs. A found path does not promise execution.

### Predicate control of return sites

`describe_call_flow(call_id)["control_flows"]` reports the return sites that
the selected call helps choose. Each record identifies the predicate, its
branch, the ordered guard path and the complete source span of the return.
The path can contain other calls and guards whose outcomes are already known
on that path. A call that controls a return site can have an empty
`return_flows` list when the return expression uses a constant.

For a local identity predicate such as `def p(a): return a is True`, storing
`t = p(a)` before testing `t` preserves the dependency on the reaching value
of `a`. Two calls that test the same unchanged object can yield equal Boolean
results and still have distinct source IDs. Copying or negating a saved
Boolean preserves its relationship to the original evaluation. Testing the
original object again can invoke user code again. Unresolved calls, unsupported
operations and analysis budgets retain the usual value-flow boundaries.

## Current supported subset and boundaries

Instance-field write records identify a source-level receiver, field, value,
conditions and evidence. `instance_field_state_candidates` groups possible writes
and their known ordering; partial or unproven completion is not a runtime final
state. A value marked `exception_write_candidate` and `value_incomplete` may
have been written before a call raised. The prior field value remains possible;
the marker does not prove that the write completed or identify the exception.
Dynamic method dispatch and incomplete effects retain their own boundaries.
For a direct receiver field assignment, `unsupported_assignment` with
`partial_support: "instance_field_state"` means the field-state candidate is
recorded while descriptor and custom assignment effects remain unmodeled.
It does not establish that the candidate was stored at runtime.
Resolved source functions that assign a receiver field retain the prior field
candidate unless ordinary attribute storage is proved: a descriptor or custom
`__setattr__` can intercept the write. Unproved effects report
`field_store_unproven`. The bounded `fresh_plain_receiver_straight_line` proof
recognizes a fresh simple source class and an unexposed straight-line sequence
of single-write helpers; it reports the receiver class, allocation evidence and
source-binding assumptions with an exact write. Other cases remain candidates.
For a direct named call used as a statement expression, assignment value, return,
guard or loop head, a resolved no-argument source function whose sole statement
raises a confirmed builtin exception class, optionally constructed from constants, stops evaluation
of later arguments when earlier arguments are only names or constants. The raised
type remains unknown where construction may itself fail. Conditional raises and
other unproved completion paths remain conservative.

### Explicit source classmethod bindings

`FlowCall.class_method_bindings` separates a source lookup/binding explanation
from runtime target confirmation. For a direct source class, stable import or
simple alias, a uniquely selected builtin `@classmethod` can report
`status="source_bound"` with `basis="source_snapshot"`. Facts distinguish the
`receiver_class` from `definition_class`: an inherited method binds `cls` to the
derived receiver, not to its defining base. `implicit_binding` describes that
receiver binding; existing argument sources and binding issues still describe
the remaining positional/keyword/variadic arguments. An unknown `**kwargs`
expansion can therefore remain `binding_status="uncertain"`.

The explanation includes descriptor, class/name-binding and call-site evidence,
`source_hashes`, branch conditions and explicit assumptions.
`runtime_target_confirmed` is always false. In particular, source snapshot
bindings, standard builtin descriptor/metaclass lookup and absence of external
monkeypatch/import-hook or unmodeled indirect mutation are assumptions, not
discovered runtime guarantees. A method in the receiver's own class dictionary
can be explained without resolving every base; unresolved bases add the explicit
`unresolved_bases_use_standard_metaclass_lookup` assumption. Inherited selection
requires a source MRO. Source-defined custom metaclasses, class decorators,
creation hooks, shadowed descriptors, extra method decorators, conflicting member
bindings, recognized method/code writes and ordinary class-argument escape
prevent the proof. Unknown/mixed/nominal-parameter/factory/configuration receivers are not
promoted to a direct source binding merely because one candidate exists.

An ordinary parameter can retain a proven source class through exact synchronous
call edges. Its value carries `source_class_origin` with `basis="source_symbol"`,
the class identity, source evidence and the ordered `call_context` edge IDs.
`analysis_contexts.parameter_facts` keeps that origin separate for each incoming
edge. A proven builtin classmethod's implicit receiver can carry the same origin;
the other arguments can still have dynamic-expansion binding boundaries.
The nominal class attached to a raw classmethod or `__new__` entry is not such
an origin. Mixed/partial values, projections, recognized attribute writes/deletes
and unmodeled class escapes, including implicit receivers, closure captures and
classes held in local containers, invalidate the proof. Re-reading an escaped
global class symbol does not restore that proof within the same path. Local
aliases retain identity, not an independent class.
The existing function/context budgets also bound this propagation.

Known source base classes participate in origin invalidation. Exposing a base
also invalidates dependent local subclass aliases and later subclass-symbol
reads, so an ordinary helper cannot recover a stale inherited lookup proof.

The existing `dynamic_class_receiver_override_possible` boundary is not removed.
Only a proved direct source binding annotates it with
`boundary_kind="assumption"` and `binding_status="source_bound"`. Other cases
retain uncertainty; evidence-bearing issues appear in
`class_method_binding_unconfirmed` and the binding record. Visible writes across
the supplied source snapshot are conservative hazards with
`reachability="not_proven"`, not assertions that the writer executed. Dynamic
attribute mutators are recognized syntactically as possible writes even if their
names could be rebound. The bounded scan follows only simple source class/import
aliases, not arbitrary heap aliases or general mutation summaries. Ordinary class
aliases are accumulated conservatively across assignments/branches, so a writer
cannot silently lose another possible source class; this may retain unreachable
hazards and is not a path-feasibility proof. Ordinary class
arguments to earlier calls remain escape hazards even when the call has a source
target; this narrow proof does not prove that helper pure.

Bindings are retained within `analysis_contexts` and merged conservatively.
Downstream tools should pair the fact with its receiver, target, arguments,
conditions and incoming call ID, and inspect all associated boundaries. A proved
context does not authorize treating another merged context as confirmed or
discarding other boundaries. No compatibility/rejection/repair policy is encoded.
The source-write scan is capped at 1,000,000 AST nodes and receiver/base inspection
at 64 classes; exhaustion reports `class_binding_budget` as an unconfirmed issue.
The existing query/expansion budgets and recursion guards remain in effect.
The larger finite cap accommodates full source import closures without dropping
files or mutation checks; the write scan remains cached within each query.
The optional pandas 2.0.0 regression uses the hash-pinned 280-file closure in
`tests/fixtures/value_flow_classmethod_binding/pandas-2.0.0-import-closure.json`.
Set `PCRESOLVE_PANDAS200_SOURCE` to the matching source package directory when
running the real-source tests outside the local PCBench workspace.

### Source constructor invocation bindings

Source class queries may additionally expose `retained_instance_attribute_stores`
inside `entry_binding`. Each record describes an ordinary fresh-instance dictionary
store that is not overwritten or deleted by the bounded constructor/method closure.
It includes the exact store span, checked source methods, source hashes and premises.
The scope is `normal_constructor_return_after_store`: the consumer must still
establish that its selected execution reaches this store. These records do not
observe execution, prove arbitrary method completion, or describe initialized
instance state. Custom attribute protocols, slots, descriptors, receiver escapes,
open dispatch, recursion and exhausted proof budgets supply no retention witness.
Class mutation and escape checks charge syntax that can carry references or
effects. Primitive constant leaves and AST operator/context markers are skipped;
their parent operations still inspect literal names used by reflected writes.
This avoids exhausting the proof budget on repeated literal data without raising
the bound or omitting later name-bearing writes, containers or closures.
Class namespace formation separately counts the expressions evaluated by class
and function definitions, including defaults, annotations and decorators. A
method's deferred body does not consume that namespace-formation budget. Global
mutation checks and subsequent method/effect analyses still inspect those bodies.
An unshadowed builtin `property` decorator and its local `getter`/`setter`/`deleter`
chain can form a class namespace without executing the accessor bodies. The
`builtin_property_namespace_construction` premise records that distinction;
it does not establish safe descriptor reads or writes. Import aliases, preceding
class bindings, evaluated defaults and annotations remain checked. Visible builtin
namespace writes, reflection, module escapes and exhausted scans prevent this
premise. Source dependencies cover the inspected snapshot, with an explicit
`no_unmodeled_indirect_builtin_mutation` assumption. Unused descriptors therefore
need not block an ordinary constructor entry, while actual descriptor operations
still require their own execution proof.
A unique ordinary source function decorator can also supply
`source_function_namespace_preservation` when the existing bounded decorator
effect analysis proves both original-function identity and execution binding
preserved, without unresolved effects. Its source hashes and assumptions become
constructor-binding premises. Returning the original function alone is insufficient:
unknown calls, replacement wrappers, execution-attribute writes, ambiguous lookup
and exhausted checks remain unconfirmed. A decorated initializer requires this
same proof for its own decoration before its body can become a constructor entry.
`capture_mapping_parameter` additionally names a direct `**kwargs` capture only
when its sole source use is this store and the destination is never read by the
constructor's checked method closure. This proves preservation of captured keys,
separately from retaining the mapping object. Consumers must also establish the
actual builtin keyword-capture binding; arbitrary mapping aliases do not qualify.

For an explicit source class call whose selected target is a source `__new__`,
`constructor_bindings` can establish the implicit first class argument under
standard builtin type-call lookup assumptions. A known source MRO, unique member
and supported descriptor are required. Class decorators/custom metaclasses,
creation hooks, visible allocator writes, incomplete/escaped class origins and
argument-evaluation invalidation prevent this proof. Explicit same-named
keywords duplicate the implicit class parameter unless it is positional-only.
Definitely invalid literal keyword expansions remain unconfirmed.

When ordinary builtin allocation selects a source `__init__`, the same fact
instead records `phase="__init__"`, `execution_scope="init_invocation_only"`
and an implicit `constructor_instance` argument carrying the actual class as
`instance_type`. Exact incoming binding preserves that receiver in initializer
expansion, including inherited implementations. An explicit same-named receiver
keyword conflicts unless the formal is positional-only. Initializer writes,
unknown class origins and argument effects prevent the binding proof.

An allocator fact covers `new_invocation_only`. `body_execution` separates a synchronous
body from deferred execution; it does not assert normal completion.
`instance_state="unmodeled"` excludes initialized instance state, automatic
`__init__` execution and complete construction effects. Constructor selection
looks up `__new__` across the source MRO before considering `__init__`; a direct
initializer cannot bypass an inherited allocator. Assigned/ambiguous allocators,
unknown MROs and customized construction cannot establish initializer execution.
Only ordinary builtin allocation permits a source initializer entry; visible
allocator/base/class writes and a truncated lookup prevent that conclusion.
An allocator entry retains `constructor_initialization_unmodeled` for the later
conditional initialization phase, even when its own binding is proven. A bare
`__new__` function query does not gain a concrete class origin. Other argument
binding, dynamic construction and existing budgets retain their boundaries.

`analyze(FunctionRef(module, class_name))` can query a source class invocation.
The returned `entry` is the selected source phase; `inputs.entry_binding` retains
the actual queried class, source MRO, implicit receiver, phase, source hashes,
assumptions and definition evidence. This is a query binding, not an invented
call site. A supported allocator starts with that class origin, including when
the allocator is inherited; an ordinary initializer receives an instance origin.
It does not claim initialized state or later lifecycle effects. Unconfirmed
bindings have no body calls and retain `constructor_entry_unconfirmed`;
unavailable/ambiguous phase definitions still raise the entry-resolution error.
Generic method queries do not acquire this class invocation binding.
Both class queries and explicit source constructor calls check restricted
namespace evaluation throughout the source MRO. Unknown class-body values,
decorators, evaluated defaults/annotations and other executable class statements
cannot establish the original allocator or initializer: they can install
descriptors or creation hooks that replace it. Literal namespaces and proven
builtin method descriptors retain their phase binding. A zero-argument source
instance can also be a class value when ordinary construction and the absence
of creation-time hooks are proven from its restricted source MRO. Its source
hashes join the constructor premise; its later descriptor reads remain a separate
proof. Unknown factories and locally shadowed constructors do not qualify.
Inspection exhaustion retains `constructor_class_definition_budget`; failed
entry bindings supply no body calls. This is separate from proving a complete
constructor lifecycle.
Constructor lookup can select one final implementation after import-backed
`typing.overload` declarations, recording `stdlib_typing_overload_binding`.
This bounded form requires simple annotations and constant defaults. Shadowed
decorator aliases, effectful declarations, repeated implementations and a final
overload declaration cannot establish that member binding.

Single `in`/`not in` comparisons evaluate each operand once in left-to-right
order. An unknown right-operand shape retains the evaluated dependencies;
it does not repeat operand calls or apply their effects a second time. This
does not establish the behavior of an arbitrary containment protocol.

### Source-proven callable arguments and literal dispatch

`analyze()` and `expand()` specialize ordinary parameters using complete,
exact incoming bindings to source callables. Parameter dependency roots remain
parameters; optional `callable_type`/`callable_evidence` retain the source identity
and incoming evidence. Aliases and multi-hop helpers preserve this fact until
rebinding, attribute mutation or unknown escape invalidates it. Strings, names,
annotations and `callable()` tests do not prove a particular function identity.

An `is` comparison against one stable, undecorated module-level source function
can refine a direct parameter/capture or local callable alias on its equality
branch. The same fact applies on the false branch of `is not`, including a
surviving branch after an early return. `callable_type` retains the target while
the dependency root stays a parameter/capture; `callable_evidence` and
`conditions` retain the guard. Source module attributes and exact local aliases
can supply the reference function. Unknown attribute protocols, decorated
references, chained comparisons and `==` do not establish this identity.
An inequality alone does not select another callable. Incompatible closed
incoming identities exclude that branch; joins, rebinding, writes and escapes
do not turn a conditional fact into an unconditional target. Compound guards
are not replayed as identity proofs after calls or other modeled effects.

An otherwise uncertain binding caused only by dynamic argument expansion can
retain individually exact ordinary callable and immutable scalar facts on normal
call completion. Their `conditions` include `normal_call_binding` with the call
and explicit parameter/argument; a duplicate key can still prevent execution.
Ambiguous positional packs, invalid bindings and ordinary container/capture
specialization do not acquire this exception. A partial binding is not complete.

`calls[*].callable_sources` records the callable expression. `analysis_contexts`
keeps each incoming call's target and argument facts together. Consumers can
follow `incoming_call_id` using the existing `FlowAnalysis` objects; no JSON
handoff is required. The top-level call conservatively unions contexts, so it
may have bounded candidates or no target even when one context has a unique
source target. These are source facts, not guaranteed runtime identities.

Closed local and module-level literal dictionaries can select source callables
by constant key. Dynamic keys retain bounded alternatives and a possible-key
failure boundary. Module tables must have one literal assignment and no visible
write or escape; unknown/incomplete sources cannot produce a unique target.
Module tables are limited to 64 literal entries. Callable expansion shares the
existing function/call budgets and recursion protection, with incoming facts
included in the cache key; generic helpers never inherit another caller's
callback identity. Decorator and import-rebinding guards continue to apply.
Candidate lists are limited to 64 sources. An incomplete callable identity
keeps its known candidates but reports `definition_unavailable` and
`callable_identity_incomplete`, not a closed set of runtime alternatives.

### Literal-selected early returns and finite-key deletion

For complete ordinary bindings, bounded builtin scalar/tuple/list `literal`
facts can select a side-effect-free truth test such as `if not values`.
The selected source body reuses the existing effect and returned-object proofs.
A modeled pop/clear before that return applies first; the alias then observes
current contents. Guard `conditions` include the incoming literal binding and
source evidence. Unknown calls, writes or escapes invalidate mutable literal
facts, including local aliases. Tuple/list literals have at most 64 scalar
elements (128 AST nodes); branch selection is restricted to eight decisions.
Exhausting that limit reports `literal_branch_budget` and prevents an alias
strong update.
The existing proof/function/call budgets and recursion boundaries still apply.

Generic early-return summaries expose `return_objects` and callers expose
`conditional_returns` with `completeness="partial_paths"`. These symbolic facts
describe only the guarded alias path, not the whole helper's purity, definite
runtime branch or unconditional returned container. Unknown/mixed returns,
copies/reconstruction, exception/finally paths and unmodeled mutations remain
boundaries; partial path facts never authorize an unconditional strong update.

A complete helper can summarize `for key in keys: if key in mapping:
del mapping[key]` over an ordinary mapping parameter. Application requires a
proven shared builtin dict, complete binding and a source-proven tuple/list of
finite string keys. Existing mapping removal machinery preserves open remainder
roots and adds each removed key to `excluded_paths`; finite allocations remain
finite. `sequence_binding`, `loop_evidence` and `operation_conditions` explain
the incoming keys and membership guard. The deletion applies on normal helper
completion, not on caller exception-handler paths. Guarded absence avoids the
unguarded required-key `KeyError` assumption; it does not prove every behavior
of the helper can complete successfully.

Unknown calls, extra writes, escape, exception handling and unknown sequences
prevent the complete summary. Where the mapping/sequence identity is still
proven, a conditional deletion *site* may remain in `effects` with
`status="partial_behavior"`, `completion="unproven"`,
`reachability="not_proven"` and unknown final state. It does not mutate caller
state or prove final key absence. In particular, no function named
`warnings.warn` is assumed pure or non-throwing. A later unmodeled ordinary
mapping helper widens prior exclusions, rather than retaining stale absence.
An earlier helper mutation of the incoming key list, including through another
formal bound to the same object, invalidates finite iteration inference with
`mapping_effect_unproven` / `modified_finite_sequence`; old incoming keys are
not used as a deletion postcondition.

### Restricted source class-attribute state

Class receivers with a known ordinary source MRO can retain a source class
written to an attribute and subsequently read on the same receiver. Structured
`attribute_provenance` keeps receiver identity, assignment/read locations and
conditions; private attribute storage respects the lexical class's name
mangling. State stays local to that summary/context, never in a global heap
cache. Calls invalidate pending attribute state, and method monkeypatches,
custom metaclasses/decorators, unknown writes or receivers cannot use this proof.

Initial `None` does not select an unconfigured branch. A write in only one branch
keeps a conditional source class with `value_incomplete=true` and
`class_attribute_state_unknown`. A supported allocator/ordinary constructor can
carry `instance_candidates` from that source path; downstream method candidates
remain `receiver_unresolved` when configuration alternatives are open. Complete
write/read paths can use `instance_type`; closed different class paths have
bounded method alternatives. Existing dynamic override/construction boundaries
remain. This is not general global configuration/heap analysis, and neither a
default factory nor a source candidate proves the actual configured backend.

The analyzer now separates syntactic call coverage from flow evaluation.
Calls behind unsupported statements or unreachable exits are retained with
`analysis_status="not_analyzed"`; they do not claim executable flow paths.
Collection remains subject to the call-site budget. `target_status` and
boundary records distinguish `builtin_boundary`, `receiver_unresolved`,
`flow_not_analyzed`, and missing definitions. Boundaries include callee spelling.

`receiver_sources` records method receivers independently of explicit arguments.
Same-class and inherited methods on the unchanged first receiver parameter or
its direct aliases can be expanded as static candidates, with an implicit
receiver binding in `argument_sources`. Local variables assigned a statically
resolved class construction retain nominal receiver evidence. If branch merges
produce multiple receiver types, `target_candidates` reports bounded
alternatives instead of selecting one. `dynamic_method_override_possible`
remains explicit: these are source candidates, not guaranteed runtime dispatch.
Incoming `instance_type` / `instance_candidates` take precedence over the
method's lexical owner, including in inherited initializers and receiver aliases.
Missing, incomplete, or shadowed incoming targets do not regain a nominal target
through that lexical fallback.
Source instance lookup also requires an unchanged source MRO and member binding;
custom attribute lookup, visible member writes and unknown descriptors remain
unresolved. Unmodeled calls exposing a typed receiver invalidate its aliases
for later instance lookup, while preserving the already selected call target.
Exact ordinary helper parameters and plain bound-method receivers can retain
direct incoming instance evidence. Plain methods expose an exact implicit
receiver binding, including receiver/keyword conflicts and positional-only
exceptions. Instance evidence invalidated by argument evaluation becomes an
incomplete incoming receiver, rather than regaining the lexical owner's type
inside the previously selected method. Generic parameters gain no instance type.

A bounded synchronous helper can expose a partial `class_attribute_write_set`
effect for an exactly bound source class parameter. Literal attribute assignment,
deletion and unshadowed finite-name `setattr`/`delattr` can bound the possible
writes, under ordinary source-MRO/type lookup assumptions. This preserves other
attribute lookups on normal return, not attribute values or whole-function
effects. `class_lookup_mutations` travels with class/instance facts across exact
edges; class return caches include those incoming facts. A matching written
method stays unconfirmed even after a later unrelated cache write.

Affected classmethod bindings expose `lookup_preservation` and `lookup_hierarchy`,
with the helper/caller/class source hashes. Unknown/dynamic names, class escapes,
uncertain aliasable parameters, reflective access, descriptors, structural
attributes and exhausted proof budgets do not establish preservation. Private
method lookup after such writes also remains unconfirmed. No configured backend
or cache payload type is inferred from this partial effect.
Finite names include local string literals, bounded concatenations and exact
explicitly supplied ordinary string arguments. Optional `name_bindings` records
retain those supplied literals, source slots and evidence. Unknown inputs and
source signature defaults do not seed this proof; a callable's current defaults
are separate state. Different branch values do not become a single name. A local
caller variable without an incoming literal fact remains unknown. String
arguments to attribute builtins
retain their literal spelling, while attribute syntax uses lexical private-name
mangling. Finite `for` loops over fresh list/tuple literals of strings can also
contribute a write set, including nested loops and `else` blocks. Every possible
write is retained; writing a method inside a loop still invalidates that method's
lookup. The loop's source span is included in the effect evidence. An empty
literal skips its body. Iteration over caller/local objects, comprehensions,
dynamic elements, `break` and `continue` remain unsupported. Each literal sequence
is limited to 64 strings of at most 2000 characters, and expansion consumes the
same bounded source-work budget as the surrounding effect proof. These facts
still prove only other-attribute preservation on normal return, not completion
or class-decorator identity.

Constructor selection can separately admit a bounded source class decorator
whose sole ordinary parameter is returned unchanged at one final return. The
parameter cannot be rebound, and the rest of the body must have a complete
`class_attribute_write_set` under the rules above. Protocol attributes, class
escapes, dynamic names, replacement returns and unproved decorator factories
remain unsupported. `class_decorations` on entry/call constructor bindings records
the decorator, written names, source/return spans, hashes and assumptions. Identity
is conditional on normal decoration return; neither successful decoration nor
ordinary instance attribute protocols follow. Allocation/instance-state and
function-decorator proofs retain their existing stricter restrictions. Extra
decorator source dependencies participate in constructor binding validation.

Direct reads and unshadowed `getattr`/`hasattr` are admitted only after
this same helper definitely overwrites the attribute with a builtin literal
payload on every incoming branch. Deletion or an unknown subsequent value loses
that evidence. Preexisting attributes, conditional initialization probes,
descriptor results and deferred class captures do not establish read safety.
Local assignments can carry a builtin literal payload through ordinary aliases
and annotated assignments before the write. At a branch join, every incoming
branch must retain such a payload; the literal values may differ because the
proof only excludes descriptor invocation. Rebinding an alias to an unknown
value kills its evidence, while rebinding another name does not change an object
already written to the class. Supporting assignments remain in the effect's
source evidence. This does not infer exact cache contents, constructor return
types, incoming argument values or source defaults.

A bound source class entry may explicitly request
`analyze(..., conditional_source_state=True)`. This separate query mode retains
source lookup after a source call with unmodeled class effects only under a
`source_state_preserved` requirement. It does not establish harmlessness,
normal completion or path feasibility. Each requirement records its source
class, effect call/target/span, `status="required"`, `runtime_confirmed=false`
and `feasibility="not_proven"`. `conditional_source_bindings` matches the later
lookup, source hashes and required conditions; `source_lookup_candidate` in an
ordinary result identifies an available conditional requery, not a resolved edge.
For class lookups the mode requires a bound source-class entry and does not promote generic,
rebound or projected receiver parameters. Known method/MRO writes, source
binding conflicts and budgets remain boundaries. Sole normal continuations
retain their guard, and source-class identity guards can exclude incompatible
branches. `candidate_paths` keeps each allocated receiver candidate's conditions
separate. The ordinary analysis mode remains the default. Expansion restores
its input mode, and these conditional facts must not be reused as ordinary
binding/effect proofs or to decide parameter consumption.

A bounded plain function with a named `isinstance` class probe may also request
this mode. A direct source initializer can expose a
`conditional_constructor_signature` reference under a required
`source_constructor_lookup` predicate. The reference records source hashes,
call evidence, preceding type-check IDs and the original unconfirmed binding
issues. Its `scope="signature_only"` permits signature comparison, never an
implicit receiver, body execution or constructor lifecycle proof. Ordinary
constructor bindings stay unconfirmed. The bounded definition grammar permits
literal namespace values, unshadowed builtin `dict`, builtin property chains,
and limited annotations; annotation lookup remains conditional. Custom
construction, visible method replacement, unknown decorators/factories, other
class escapes and exhausted budgets produce no such reference.

For a restricted source class, an optional `class_read_bindings` premise can
prove that a named attribute is absent or holds a builtin literal payload.
The proof checks the source MRO, class-definition evaluation, literal namespace
values, recognized writes and class escapes across the source snapshot. It
also checks the closed ordinary MRO method set for receiver escapes and
unproved reads/calls. Sibling calls retain only the invariant, invalidating
local presence proofs; descriptor access, indirect helper escapes and method
namespace replacement remain unconfirmed. This is a bounded preservation
check, not a general interprocedural effect analysis. It rejects descriptors,
unknown factory values, dynamic/reflective writes, method
replacement and incomplete or exhausted checks. Private names use their lexical
class mangling. The premise does not assert that the attribute is present.
An unshadowed `hasattr` test may then refine the present branch; merging it with
a branch that definitely writes a builtin payload permits a subsequent read.
Deleting or replacing that value still invalidates the local read proof.
The bounded write set retains `read_basis="source_class_attribute_invariant"`,
`read_premises` and `read_evidence`, including the exact class/helper/call and full
snapshot hashes. Its `value_completeness` remains `unmodeled`; this is neither a
cache-content/return-shape fact nor a default-backend assumption. Unsupported
direct preexisting reads and general constructor-backed cache payloads remain
outside this subset. Budget exhaustion retains `class_attribute_effect_budget`.
An all-underscore lexical class name leaves private names unchanged, consistently
in both class-write effects and stored-attribute provenance.
This local read check proves neither the helper's return payload nor effects on
other arguments; `value_completeness` stays `unmodeled`.
An optional `class_metadata_bindings` record can bind an exact source class's
canonical `__name__` at a helper's call entry. It uses a standard source MRO,
restricted class-definition evaluation and no recognized metadata writes or
class escapes in the selected source snapshot. Ancestor creation hooks, custom
metaclasses, unknown descriptors and evaluated defaults/annotations prevent the
literal. The record retains the full snapshot hashes, assumptions and explicit
issues; `runtime_value_confirmed` stays false. A bounded write set that uses this
value includes `name_basis="source_class_metadata"`, `name_metadata` and
`name_evidence`. This permits finite computed names, not conditional cache-read
safety, return payload types or backend selection. Exhausted checks retain
`class_attribute_effect_budget`.
The escape index also retains class references contained in local containers,
aliases, unpacked assignments and lambda captures. Passing or invoking those
values, writing through their projections, storing a class into an attribute or
subscript, or directly returning/yielding a class reference prevents the
metadata proof. Function and lambda parameters shadow enclosing references.
These are conservative escape hazards, never exact class identities or a heap
model. Call-result provenance remains separate: assigning `Factory()` does not
identify its result with `Factory`, and a nested constructor call inside an
unknown call argument is not assumed to return an ordinary instance. The index
uses its existing finite node budget and query-local cache.
An ordinary helper's omitted argument stays aliasable even when the source
signature spells a primitive default: `__defaults__` and `__kwdefaults__` can be
replaced through aliases. Explicit primitive argument facts, including
`NoneType`, are separate from omitted values. A modified callable, or a top-level
helper without a stable source binding, cannot establish this partial effect.
The existing source-bound classmethod default assumptions remain explicit.
Literal class names and imported aliases also respect an invalidated receiver:
a lexical definition cannot restore its stale method target. A method selected
before argument evaluation keeps that selected target; its body receiver state
can still become incomplete during argument evaluation.

Source-proven class names, aliases, imports, and nested classes retain
`kind="class"` and a structured `class_type`. When every normal factory return
has a known direct class identity and there is no implicit fallthrough, a later
local `impl = factory(); instance = impl()` can use that identity. The factory
call's `result_sources` records the class and return/call evidence; the
constructor result records `instance_type` and the linked class evidence.
Multiple known class returns remain alternatives, not a unique constructor or
instance type. Unknown returns, ordinary parameter-return dependencies, missing
branch bindings, rebinding, and incomplete proofs do not acquire a class type.
Custom metaclasses, decorated classes, unavailable MROs, and custom `__new__`
semantics retain `dynamic_construction` and do not supply an instance result.

Unshadowed `object.__new__(known_class)` can report a nominal instance result
without a Python allocator definition. A supported
`super(CurrentClass, known_receiver).__new__(known_class)` additionally requires
a complete MRO proving that the next allocator is the builtin. Its
`target_status="builtin_allocation"` has no selected Python target;
`builtin_allocator_source_unavailable` records the unexpanded builtin body.
Unknown classes, shadowed builtins, custom allocators, and visible receiver
attribute mutation leave subsequent receiver calls unresolved.
Explicit builtin allocation bypasses the allocated class's own `__new__` and
`__init__`; it therefore has a separate source-layout/definition guard from
ordinary `Class(...)` construction. A custom `__new__` on that class does not
invalidate an explicit object allocation. An assigned, replaced or source-defined
allocator selected by `super` is not treated as `object.__new__`.
Both explicit forms preserve conditional class candidates, attribute provenance
and `value_incomplete`. Dropping an unsupported layout alternative keeps the
remaining candidates incomplete. These facts can identify possible instance
methods while configured state and actual dispatch remain unresolved; they do
not select a default backend or prove initialization.

For a source-class receiver, classmethod binding preserves the first parameter's
root and adds `class_type`. In a `Derived.root` context, a super call into a base
helper can therefore resolve `cls.default()` to `Derived.default`. Generic base
entry analysis retains the base context. Internal summaries are keyed by both
function and class receiver, and fresh analyses reset those caches. Public
`functions[*].receiver_contexts` records the contexts used; a source call reached
through different contexts unions its candidates and never selects a conflicting
unique target. `dynamic_class_receiver_override_possible` remains explicit.
If any context lacks a complete receiver proof, known candidates may remain
listed but the merged call stays unresolved; typed result sources carry
`value_incomplete` rather than claiming all contexts have that type.

Consumers can follow `result_sources`, `receiver_sources`, implicit
`argument_sources`, and `target_candidates` while retaining their evidence,
conditions, and boundaries. Class attributes holding configuration state are
not a general heap model: a default factory returning a class does not prove
that a mutable configuration attribute currently holds that default. Neither
these receiver facts nor existing mapping effects decide keyword compatibility.

A narrow return-to-receiver rule handles `self.accessor().method(...)` when
every normal return of the local, undecorated accessor reads the same instance
field and the field has one unconditional constructor assignment in `__init__`.
A conditional expression assigning one of several known local constructors
can produce bounded `target_candidates`; if any receiver type lacks the method,
no target is selected. `receiver_type_evidence` connects each candidate to the
field assignment, all accepted return statements, the accessor call, and the
downstream call. A single source candidate uses
`target_status="returned_field_candidate"`; multiple candidates use
`target_status="bounded_alternatives"` with no selected `target`. In both cases,
the accessor and downstream dispatch remain subject to override boundaries.
Reassignment, unknown constructor/type, incomplete return paths, dynamic
attribute hooks, and insufficient call budget leave the receiver unresolved.

VPPDetector can consume `calls[*].target_candidates` together with
`receiver_type_evidence` to explore candidate downstream signatures and use
the linked evidence for explanation. It must retain `dynamic_accessor_override_possible`,
`dynamic_method_override_possible`, decorator, depth, and budget boundaries as
uncertainty; PCResolve does not decide whether a keyword is accepted or rejected.

For a module-level variable assigned once by a source class constructor and
called through a module or direct import alias, `target_candidates` may include
the class's `__call__` definition. The selected source candidate has
`target_status="callable_instance_candidate"`; it is not a guaranteed runtime
target. `callable_instance_evidence` identifies the variable, class, assignment,
constructor, constructor argument-to-parameter bindings and source expressions,
and invocation. Local module-symbol constructor arguments include preceding
source assignments when available. Existing invocation `argument_sources` and
`parameter_bindings` remain separate. A
`dynamic_callable_instance_override_possible` boundary accompanies the source
candidate. Reassignment, conditional assignment, unknown construction, and
visible method mutation leave a `module_callable_instance_unresolved` boundary
and no candidate. VPPDetector can combine the candidate, constructor provenance,
and ordinary argument flow to inspect a validator implementation; PCResolve
does not derive allowed keys or compatibility outcomes.

The optional `callable_instance_evidence.binding` can establish a conditional
source binding for a direct, undecorated, non-inherited construction. It keeps
`target_status="callable_instance_candidate"` and `runtime_target_confirmed=false`.
An initializer limited to finite primitive/container assignments can expose
`receiver_state`, with omitted literal defaults included. Custom lookup,
descriptors, constructor effects, visible state writes/escapes, module aliases,
class mutation and exhausted budgets produce `status="unconfirmed"` and issues.
The constructor state is conditional on normal construction, the recorded
snapshot and no unmodeled indirect instance/state mutation; it is not an
unconditional observation of a live object. Consumers must separately check
effects along the executed body.

The dynamic callable override boundary is an assumption only for a matching
`source_bound` fact. Source hashes use the declared
`utf-8-sig-universal-newlines` policy; `snapshot_sha256` fingerprints the complete
input hash map. Incoming contexts retain the evidence, and conflicting merged
evidence is discarded. State expressions are bounded by 2,000 nodes and the
source-use inspection by 1,000,000 nodes, within cooperative query budgets.

Exact ordinary arguments can carry `container_binding` shape/origin evidence
through a source helper without replacing its generic return/alias facts or
reopening finite contents. A dict's direct, argument-free `copy()` may receive
the builtin protocol when no preceding unproved use of that input or alias
has occurred. Unknown shapes, contents or effects retain boundaries; this
does not generally model mutation through ordinary formals.

Calling a source class resolves to its `__init__`, or to `__new__` when no
`__init__` definition is available. Both `super().method(...)` and the nominal
two-argument `super(CurrentClass, receiver).method(...)` form traverse available
bases. An inherited entry selector such as `DataFrame.take` may select the
defining `NDFrame.take` source. Fully available bases use C3 lookup;
unavailable/dynamic bases remain boundaries. Decorated callers and decorated
target methods retain `decorated_caller_semantics` or
`decorated_target_candidate` boundaries rather than being treated as exact
runtime dispatch.

Unshadowed builtin `staticmethod` and `classmethod` decorators use their Python
descriptor binding rules. A simple local decorator that accepts one function
and returns one nested callable can resolve to that replacement. A single
synchronous source decorator with one parameter can preserve the original
target when every normal return returns that unchanged parameter, a final
return prevents implicit fallthrough, and the supported statements contain
no parameter rebinding or direct callable mutation. Its source definition,
parameter, and returns appear in `decorator_identity_evidence`. Metadata writes
and opaque calls retain `identity_decorator_effects_unmodeled`: preserved object
identity does not prove the absence of effects. Replacement, capture wrappers,
unknown decorators, unsupported control flow, and proofs exceeding the bounded
AST size are not stripped to the original function. Other descriptors, unknown
bases, arbitrary decorator factories, and dynamic replacement remain boundaries.

### Function-level decoration effects

Every function summary exposes additive `decorator_effects` (empty when there is
no decoration). Unlike `FlowCall.decorator_identity_evidence`, this is available
when the decorated definition itself is the analysis entry:

```python
analysis = analyzer.analyze(FunctionRef(module="entries", qualname="documented"))
summary = next(item for item in analysis.functions
               if item["function"] == analysis.to_dict()["entry"])
fact = summary["decorator_effects"][0]
assert fact["identity_status"] == "preserved"
assert fact["body_binding_status"] == "preserved"
```

The exact original `function`, decorator `expression` span and source `target`
are distinct identities. Records retain effects, branch conditions, evidence,
source hashes and assumptions, optionally with `receiver_class` and constructor
parameter binding evidence. `completion="normal_return"` scopes a proof to normal
completion; it does not establish that the decorator completes or never raises.
`runtime_target_confirmed` is always false. Source bindings, builtin function
attribute behavior and absence of external monkeypatch/import hooks remain
explicit assumptions, not observations about runtime state.

A supported callable-object identity proof may also appear as
`callable_object_identity_proof` on its decoration record. It identifies the
original function and decorator expression, records that only `__doc__`
metadata is changed, and lists the decorator source files, supporting source
hashes and assumptions. The proof is conditional on normal decorator return and
completed module initialization; it does not confirm the runtime target.
Consumers must match the function and expression and validate every supporting
hash before using the fact.

`identity_status` is `preserved`, `replaced` or `unknown`.
`body_binding_status` is separately `preserved`, `modified` or `unknown`.
Returning the input after a `__code__`, `__defaults__`, `__kwdefaults__` or signature
metadata write cannot prove original execution/binding behavior. Signature
metadata and unsupported attributes retain `unknown`, distinct from recognized
code/default writes with `impact="execution_binding"`. `modified`
describes a recognized source replacement/write; effect conditions must still be
read and no runtime execution is asserted. Known source helper writes retain the
helper FunctionRef and write evidence. Dynamic writes and unknown helpers are
not inferred safe merely because a final return names the original parameter.

The private flow adapter proves only a single, source-located decoration:
ordinary synchronous function decorators; a factory whose body is exactly a
returned nested decorator with literal captures; and direct/module-level
constructor-backed instances with ordinary source MRO, simple initializer state,
inherited `__call__` and bounded zero-argument `super().__call__`. Ordinary local
aliases and finite branches are followed. Only input-function `__doc__` writes
are admitted by a preservation proof. This allows documentation effects without
claiming the entire decorator has no side effects. Source-known function objects
are not classes, so an unshadowed builtin `isinstance(obj, type)` guard can exclude
its class-only branch, including short-circuit `and`.

Constructor/factory arguments may also read `__doc__` from a uniquely resolved,
undecorated source function. The constructor binding retains
`value_provenance.kind="source_function_documentation"`, its exact FunctionRef,
source expression and `str_or_none` shape; the content is not evaluated or
assumed nonempty. Custom class/metaclass lookup, decorated/rebound sources and
unavailable definitions do not supply this fact. Literal builtin scalar
comparisons select only the reachable initializer branch, without executing
application operators or helpers. Unknown comparisons retain their issues.

Decoration `and`/`or` expressions preserve the shapes of the operands that can
actually be returned, rather than coercing the result to bool. In particular,
source-proved `str`/`str_or_none` documentation combined with `or ""` has a
string result even when its content is unknown. Proved short-circuit operands
skip later calls; uncertain reachability retains their effects and boundaries
under prefix truth conditions. Reachable documentation/receiver states are
joined, so a conditional helper write cannot overwrite the skipped path's state.
Unknown or customized truth protocols retain
`decorator_truth_protocol_unproven`; function operands keep operation boundaries.
These refinements are internal and do not add a public runtime-type guarantee.

Conditional expressions use the same scalar truth refinement and join their
reachable documentation/receiver states. A directly constructed decorator has
`construction.lifetime="single_decoration"`; a module-level instance is instead
`shared_source_instance`. Only the former admits straight-line updates of
already initialized, builtin scalar fields. These effects use
`target="decorator_instance"`, `operation="attribute_write"`, `impact="data_only"`
and retain `before_shapes`, `after_shapes`, field path and source evidence.
Shared instances, unproved fields/values, special attributes, conditional state
writes and object escape do not acquire a preservation proof.

Builtin string `join` over a finite literal list/tuple of proven strings records
`target="str.join"`, `operation="builtin_call"`, `impact="data_only"`, the string
receiver shape, sequence shape and element shapes. Unknown/custom iterables or
elements keep their issues. This does not declare an outer formatting helper
safe: helpers outside the source set retain their own unresolved boundary.

For stable imports of `inspect.cleandoc` and `textwrap.dedent`, an exact builtin
string input supports a finite `stdlib_text_normalization` protocol. It records
the canonical target, input/output shapes, source call evidence and normal
completion, under the explicit `standard_library_text_protocols_hold`
assumption. Local source modules, visible alias replacement, uncertain input
shapes and unsupported argument binding do not acquire this protocol. This
does not model arbitrary external helpers or custom string-like objects.

Finite decoration text also supports `str.split` with an explicit nonempty
literal separator, integer indexing of its string results, and `str.format`
with literal templates and string operands. Format fields allow only empty or
numeric positions, with no attribute/item lookup, conversion or format specifier.
Effects record `protocol="finite_builtin_text"`, argument/output shapes and the
specific restriction. These are normal-completion effects, not a proof that
formatting succeeds. Fresh input-function `__qualname__` contributes only its
initial string shape, never a canonical lexical value; unknown writes and escapes
still block preservation. Factory positional captures preserve a finite tuple
of arguments rather than replacing earlier captured values. A preceding unique
module string literal can supply capture data under the explicit
`source_literal_binding_no_indirect_mutation` premise. Rebinding, class shadowing,
visible matching namespace writes, local reflection and exhausted snapshot scans
retain boundaries. All supporting source evidence and assumptions stay in the
decoration fact; no target module is imported or executed.
Class namespace formation and initializer entry selection consume this same
complete function-decoration proof for source callable instances and supported
decorator factories, as well as direct source functions. Identity alone is still
insufficient: body binding, absence of unproved effects, source dependencies and
query recursion guards must all hold. The class resolver does not independently
guess that a callable instance only edits documentation.

Guarded documentation callbacks additionally support exact builtin string
`endswith` with one literal suffix, `len` of a builtin string, and string slices
whose bounds are known integers or `None` (with a nonzero step). Finite integer
signs and scalar Boolean negation retain their builtin shapes. An unshadowed
`KeyError`, `TypeError`, `ValueError` or `AttributeError` raise with scalar data
arguments terminates that exceptional path; it does not establish that decoration
returns normally. Its `builtin_exception_raise` record has `exceptional_exit`
completion. String-length and exception protocols require a separately bounded
builtin namespace guard, whose full source dependencies and explicit preservation
assumptions accompany the decoration fact. Namespace mutation/escape, unknown
slice bounds, arbitrary exception types/causes and unsupported data callbacks
still retain boundaries. This does not approve class-property queries or imports
inside those callbacks.

A bounded `try` can retain its normal body when every handler only translates
an exception into another exceptional exit. The supported handlers match up to
four unshadowed builtin exception types and contain one scalar-data builtin
raise. Chaining may use the caught exception name, `None`, or implicit context.
Handler arguments must be immutable local data untouched by the try body, since
the exception may occur after any body prefix. The nested `exception_translation`
record carries exact try/handler spans, catch types, exception binding, argument
names, cause kind and `exceptional_exit_only` completion, under
`builtin_exception_handler_semantics`; it never claims an observed exception.
Returning or mutating handlers, `else`, `finally`, rebound inputs and custom
exception protocols remain boundaries. The try body is still fully analyzed;
this rule cannot discharge an unresolved query, iterator, unpack or callback.

For an ordinary source class query, an optional `fresh_receiver_origin` describes
the empty instance dictionary supplied by builtin object allocation at initializer
entry. It is separate from `instance_state="unmodeled"`: it does not assert that
construction completes, that a direct initializer query allocates an instance,
or that later instance state is known. Custom lookup/storage/allocation protocols,
visible class escapes or mutations, frame/GC hooks and incomplete builtin premises
prevent this origin. The source snapshot and external-observation assumptions
remain explicit.
The allocation's optional `frame_observation="native_metadata_only"` alternative
requires the complete shared `observation_guard`: source frame factories,
metadata fields, non-escape evidence, namespace guard, hashes and assumptions.
It permits only guarded native frame metadata reads, including the module-name
key of `f_globals`; frame/local-object escape, tracing, GC introspection and
unproved factory bindings still prevent allocation evidence. Imported aliases
of observer capabilities are checked by their canonical source binding.
The same guard also supports direct two-name iteration over native
`traceback.walk_stack(None)`, with a separate
`standard_traceback_frame_iteration_protocol` premise. Other arguments, escaped
iterators or frames, replaced factories and frame-metadata access without a
validated native frame binding remain open. Fresh receiver and fresh function
checks share this guard instead of maintaining independent hook-name lists.
Calls can carry `instance_method_bindings` with kind
`fresh_source_instance_method` and `instance_state="lookup_prefix_only"`. A bound
plain source method requires this allocation origin and a completely bounded
prefix with no receiver escape, opaque call, overwritten local or method field.
New ordinary dictionary stores can preserve a different method lookup; their
field names and source spans accompany the binding. Exact native keyword-capture
expansion is allowed without modeling arbitrary mapping protocols. A matching
`dynamic_method_override_possible` boundary becomes an explicit assumption; the
binding is retained per incoming context and across source-backed expansion.
The receiver origin can enter the selected helper, but cannot cross an unproved
call or authorize later ambient instance state.

A direct mapping-member checker can additionally expose
`fresh_mapping_member_checks`. The supported source body consists of one
`items()` loop, a finite attribute-name template, a builtin callability guard
raising `AttributeError`, and one setter invocation. Its
`requires_single_exact_mapping_item` status obliges the consumer to supply the
entire exact one-item dictionary. The record supplies a protected finite source
namespace, own dictionary fields, allocation/call path and source hashes;
nondunder names outside that namespace are missing under the stated assumptions.
`value_stores` describes only setters that store their sole value argument into
a previously absent plain instance dictionary field. Other setters, multiple
iterations, custom descriptors/protocols, pre-loop effects and incomplete source
premises remain unproved. These are source obligations, never runtime rejection
or lookup observations, and the older `keyword_checks` contract is unchanged.
Conflicting or unproved incoming checker contexts remove the static obligation
when summaries merge. The source namespace applies declaring-class private-name
mangling; implicit builtin dunder attributes are outside the missing-name proof.

Class decorations may bind a source factory whose first branch tests its final
class parameter against `None` and returns standard `functools.partial` of that
same source function with preceding literal arguments. The bounded factory path
has no other statement or callback. `source_partial_class_decorator` records
the source function, literal capture positions, late class parameter, factory and
partial spans, full source hashes and standard-partial/builtin assumptions. It
has `normal_factory_return_only` completion and never executes target code.
On the later class invocation, the remaining source body still requires the
ordinary class-effect proof. String captures can supply finite attribute names;
unknown callbacks, class escape and constructor-slot writes remain boundaries.
The partial namespace guard rejects module writes/escapes, saved or escaped
partial references and unsupported dynamic imports. A direct builtin
`isinstance(value, functools.partial)` is a read-only type test only with checked
lexical and snapshot-wide builtin bindings. A factory binding on its own does
not preserve any constructor or approve arbitrary alias-generation logic.

For a freshly bound literal factory table, `source_literal_loop_expansion` can
specialize one reached table loop into finite local assignments. It supports
native dictionary `items()` and finite list/tuple iteration, including nested
literal sequences. Conditions, helper calls and deferred function bodies remain
in the specialized source; this is not an effect-completeness or call-success
proof. Literal bindings are invalidated by local definitions and other rebindings.
Mutable input aliases, mutation/escape, unknown iterators, break/continue and
exhausted generated/inspection budgets stop specialization. Nested literal
dictionary keys are decoded as data, so structural slot names cannot disappear
into serialization metadata. Empty loops create no target bindings. Source loop
spans, generated/inspected AST sizes, finite iteration count and source hashes
accompany a closed decoration as `literal_loop_expansion`. Constructor admission
still requires the independent complete class-effect proof over that source.

`source_deferred_class_functions` separates plain local function creation from
execution of its body during class decoration. A private source factory can
create and return one undecorated function with no evaluated defaults or
annotations. Argument evaluation remains in the enclosing effect check. Fresh
function metadata writes and stores in nonstructural class attributes can be
bounded without executing future method bodies. The evidence records source
declarations, factory invocations, metadata/class stores, source hashes and
function-creation assumptions; its scope is `class_decoration_only` and future
method effects remain `unmodeled`. A stored function is opaque, never a literal
class-field invariant: subsequent reads/calls, reflection, escapes, evaluated
decorators, uncertain function bindings and constructor-slot stores still need
independent proofs. Nested helper returns and parameter names do not count as
returns or assignments in the enclosing decorator scope.

Fresh function creation can additionally apply default standard `functools.wraps`
when both the new wrapper and the wrapped function have proved plain-function
metadata. The namespace premise checks `wraps`, `update_wrapper`, `partial`,
`WRAPPER_ASSIGNMENTS`, `WRAPPER_UPDATES` and their builtin dependencies, rejecting
visible writes, reflective references and escapes. A wrapped argument may be
another unescaped fresh local function, or a separately checked literal-name
`getattr` on the protected source class. The latter records a
`source_plain_class_function_read` at this class-decoration prefix: ordinary
source metaclasses, class namespace formation, the MRO-selected undecorated
function, already applied inner decorators, prior direct/reflective class
writes and visible function namespace writes/escapes all participate. Unproved
base creation hooks remain a boundary. Exact string factory arguments can
specialize a lookup name, without replacing future method closure cells.
`standard_fresh_function_metadata_wrapper` records the source lookup and
metadata-only default protocol with `normal_return_only` completion. It does
not approve arbitrary descriptors, nondefault copy operations, method execution
or future effects of generated aliases.

The class escape scan distinguishes an ordinary source class used as the class
operand of native `isinstance`/`issubclass` from a class passed to an unknown
callback. This requires guarded builtin names and namespace capabilities, source
bases of ordinary metaclass `type`, and no class decorator that could replace
the object. Tuples must contain only independently proved native class operands.
A unique, unconditional local source import can supply that operand, with all
other lexical bindings excluded. Shadowed calls, custom/unproved metaclasses,
saved method values, opaque nested argument calls and actual class escapes
remain visible. This bounds escape syntax only; it establishes neither the
predicate result nor general callback purity, and it does not change ownership.

An optional `fresh_function_decorations` alternative separates computed
documentation from the binding of a fresh source function. It applies before
the declaration binds its name, with no input-function escape or execution-field
write. Native string formatting can call a source dictionary subclass whose
values remain unknown: the callback receives text/keys/values, not that fresh
function. Conditional normal completion preserves its original body without
claiming formatting success, callback purity or a concrete documentation value.
The ordinary `decorator_effects` record and its data boundaries are retained.

The alternative carries full snapshot hashes, creation/effect evidence,
native dictionary method premises and an `observation_guard`. The latter rejects
local-frame/GC discovery, escaped frame objects and function execution-field
changes. Native frame metadata loops may read code/line information and the
module-name key without exporting a frame or its locals. Guarded source module
initialization and indirect-mutation/observation exclusions remain explicit
premises, not observations of a completed import or decorator execution.

Value-flow namespace lookup separately checks bounded runtime writes through
module/class aliases, `globals()` dictionaries and reflective export setters.
An affected name, or all names for a dynamic key, cannot retain a static source
callable/builtin binding. Other exports remain independent. These guards also
apply to source helpers selected after documentation formatting, preventing a
callback from changing a later helper while its stale body is reused. Unknown
indirect mutation and scan exhaustion do not authorize an empty-write proof.

`source_class_creation_hook` describes a separate `before_class_decorators`
phase. For an ordinary source hierarchy it selects only the first inherited
`__init_subclass__` in the new class's MRO, including Python's implicit
classmethod binding. Ancestor creation phases are retained once per source
class. The initial bounded subset admits native ordinary class-slot stores and
deletes, with complete source namespaces, builtin bindings and hook execution
namespace guards. Structural writes, unknown explicit or implicit callbacks,
cooperative `super` calls, deferred hooks and exhausted budgets remain open.
An exact `cls.helper()` expression statement can additionally expand a finite
source `classmethod` graph in that new class's MRO. Each callee must have the
same native effect proof, with no explicit arguments, inferred return value or
unknown descriptor. The union includes transitive writes; any possible write
to a called method, including an ancestor creation phase or visible namespace
replacement, invalidates dispatch. Recursion, argument evaluation, unknown
conditions, more than 16 functions and exhausted shared node budgets remain
boundaries. `method_calls` records caller/target identities and source spans,
the implicit receiver, `builtin_classmethod` binding and conditional normal
return scope under `source_class_creation_call_graph`. It establishes neither
completion of the class definition nor arbitrary classmethod purity.
Creating a lambda callback does not execute its body. Immediate-expression
checks still inspect positional and keyword-only defaults; the whole source
remains subject to the node budget and class-namespace escape checks. Closures
referring to creation-function parameters or local cells remain open, including
cells assigned after the callback declaration. Calling that callback during
creation still requires a separate invocation proof. Storing it only adds the
written class slot; it establishes no callable behavior or value invariant.
Each record carries the new class and selected hook identities, source spans,
possible written slots, source hashes and assumptions; completion is
`normal_return_only`, without an observed hook invocation or initialized state.
Constructor entry and actual constructor-call bindings share these records.
Possible hook writes participate in class-function reads, fresh member lookup,
absent-name checks, plain instance stores and constructor retention. A hook-added
slot is not assumed absent or a proved setter, and an overwritten method cannot
reuse its source declaration. Thus constructor-slot preservation does not imply
that every generated class member or helper body is modeled.

Metadata-observer query templates can bind exact native literal positional and
keyword arguments through the source signature, including literal defaults and
keyword-only parameters. `query_arguments` records explicit arguments and the
defaults actually used; it is a caller obligation, not an observed invocation.
Different typed argument profiles have separate cache entries. Native string
padding, concatenation, percent formatting of private native data, and sorting
private string sequences preserve a data-only result on normal return. Class
capabilities, user formatting/sorting callbacks and unsupported defaults remain
open. These templates do not independently bind a real class input or authorize
a decorator body to execute.

Private observer-result projections use the same exact literal argument profile;
expanded arguments, evaluated expressions and invalid signature bindings keep
the observer escape unresolved. Directory-derived names retain evidence for an
exact prefix removal and restoration. A native `hasattr` result is true only
conditionally on that unchanged directory namespace; `native_member_lookups`
records the derivation without claiming an observed lookup. Source-created regex
members have separate `native_data_members` creation records and binding
obligations. Native code metadata requires callback-free code/string-varname
inputs. Optional regex captures retain their possible `None` result; slicing or
regex operations narrow data only on normal return, never prove completion.
Immediately consumed string-join generators use the same private comprehension
check as lists: receiver-field or existing-heap mutations reject the proof,
rather than disappearing when the temporary comprehension frame is discarded.
Bounded observer loops retain both zero-iteration and symbolic-iteration paths.
Normal exhaustion and `continue` enter `else`; `break` leaves only its own loop,
while returned paths remain returned. The existing loop mutation/rebinding
guards still apply. This control-flow support does not establish native MRO
contents or authorize class-member lookups on ancestors.

An optional observer MRO query retains a separate capability for ancestors;
`native_mro_queries` records source evidence, not an observed hierarchy. Its
`ancestry` input obligation requires a native type MRO and unchanged member
namespaces throughout that hierarchy. Prefix-matching ancestor lookups further
require native functions/methods or absence. Unlike a lookup on the original
directory owner, ancestor `hasattr` keeps both answers and `getattr(..., None)`
keeps a possibly absent callable. A truth guard refines that capability only
within its selected branch. Native function documentation and name metadata
have explicit callback-free input protocols; no concrete documentation is
computed. Plain native string f-strings can restore an exact directory-derived
prefix, but conversions, format specifications and changed prefixes supply no
member-presence evidence. MRO sequences, ancestor classes and callables cannot
escape as private data results or authorize invocation of the observed method.

Private native tuple rows can be unpacked into names in a single synchronous
comprehension. Row arity and each position's data shape must agree; starred or
attribute targets remain unsupported. Fresh row heaps stay reachable from the
result, while mutations to existing heaps/receiver fields still reject the
query. A provably empty private iterable skips its element expression. Native
string replacement and literal string-set membership do not invent concrete
text or membership answers; class sets retain separate creation and unchanged
binding obligations alongside regex members. Table formatting supports
immediately consumed native integer `max` generators and two-list native `zip`
comprehensions, string padding, and private-list expansion. It does not expose a
stored lazy iterator or permit key/format callbacks. Nullable native text keeps
its `None` alternative: length and padding summarize normal returns only, so
neither empty `max` nor a `None` input is claimed to complete successfully.

Class-creation hooks can additionally retain `signature_creations` for native
`inspect.Signature`/`inspect.Parameter` formation from literal metadata. Records
bind the actual import-backed constructors, native kind enums and bounded
literal names/defaults/annotations; host stdlib validation sees only those
literals and never executes target expressions. Duplicate names, invalid
ordering/kinds, expanded arguments, open inputs and constructor/enum capabilities
escaping the audited namespace keep the hook unresolved. An alias to a native
kind enum is also a route to its mutable Python enum class, so unknown use of
that alias cannot be ignored. The result is an opaque native Signature value
on normal return, not proof that the hook ran. Dynamic setter-derived parameter
lists and function-metadata writes still need their own input/effect binding.

`source_function_metadata_creation` separates a newly created function's native
metadata from its later namespace binding. Plain declarations and bounded,
identity/body-preserving documentation/module decoration can retain native
documentation/module shapes, code and source-signature formation. Documentation
write effects now record their value shapes. A later write cannot be replaced
with the original AST docstring: all possible native shapes are retained, and
open/non-text documentation or signature/execution-field changes supply no
native metadata formation proof. Non-literal annotation resolution stays open.
The initial module field additionally requires the standard source module-name
binding and no visible source writer of that module's `__name__`; the function
creation syntax alone does not establish a string module field. Declaration
syntax and decoration use the shared cooperative evidence budget, and exhaustion
publishes no partial metadata formation.
The record explicitly sets `current_namespace_binding_confirmed=false` and does
not authorize inherited member lookup, generated aliases or an observer input.
Existing fresh-class callable metadata queries can consume it for a directly
declared decorated method, after their independent creation-phase and protected
slot checks. Documentation lookup still requires a definitely native string
field; an unproved inherited-documentation fallback remains unresolved.
Default `functools.wraps` in a bounded class alias factory can also consume this
formation evidence when reading a decorated source method. The separate class
creation, prior-write, hierarchy and visible function-escape checks must still
establish the lookup. Formation does not discharge any of those checks. The
lookup records the formation and its supporting hashes and assumptions; the
generated function's future call behavior remains unmodeled by this proof.

Class creation hooks can additionally consume an immediate private class
metadata observer query with an independently bound observer entry and literal
query arguments. `class_metadata_queries` records the conditional query and its
fresh class input. The input depends only on completed ancestor creation phases,
not on the current hook's eventual proof. Matching source members require unique
declarations and native function metadata formation. Ancestor decorators,
non-function matching slots, visible class/function escapes and open inherited
documentation retain boundaries. The complete hook call graph must preserve all
queried prefixes and the class layout; both earlier and later writes invalidate
the input. A native result shape does not provide concrete member names or prove
that execution completes. Dynamic generated aliases still require independent
namespace and formation evidence.

Bounded class alias factories now retain `generated_class_members` with native
function metadata formation, literal class-store names and source write sites.
These are formation records, not proof of current member presence or future
method effects. Retained local aliases, later metadata writes and imprecise
branch joins cannot reuse stale store snapshots. A later subclass metadata
observer can consume completed ancestor decoration records only when every
matching slot write has native function formation evidence; other writes retain
boundaries. The construction orchestrator establishes ancestor decoration before
checking the current subclass hook, without reversing module dependencies.

Single-expression private data helpers may be represented by immediate lambdas
for effect validation, preserving their argument binding and parameter scope.
This does not exempt the helper body from class capability checks. Recursive,
escaping and unresolved helper uses remain open. Native string membership in
`vars(cls)` and a literal `getattr` fallback for an independently proved absent
class slot have separate namespace query records. Both require an unchanged
native class namespace and guarded builtins. The mapping itself is never exposed
by the membership projection, and no concrete branch result is invented.
Guarded native exception branches in class decorators contribute their argument
effects to the bound but do not establish normal completion. Unknown exception
constructors and protected class capabilities in exception inputs remain open.
Source exceptions are retained in the evidence; the effect-only continuation is
an overapproximation and does not authorize suppressing exceptions.

Native signature formation can retain a module-bound source marker as a default
when its unique unconditional creation uses an undecorated source class without
bases, metaclass keywords or custom allocation/initialization. Declaration,
namespace, visible class escapes/writes and module-binding guards remain
required. `default_bindings` records that origin without importing the class or
executing its methods. `value_operations=storage_only` does not establish
callback-free equality, ordering or formatting of the resulting signature;
creation-hook conditions cannot reuse the native literal-data exemption.
The native parameter-kind capability audit admits direct and local-alias
identity operands (`is`/`is not`). Those operations do not dispatch comparison
methods or expose the enum object through their boolean result. Equality,
ordering, reflection, exported aliases and unknown calls retain their separate
boundaries; this does not establish arbitrary parameter replacement protocols.
Signature creation also accepts a trailing keyword-only parameter comprehension
over an independently bound private observer's native string-list result. The
`dynamic_parameters` segment embeds that query/input evidence and retains names
as unresolved native strings. Normal-return effects do not imply valid names,
unique parameters or successful construction. Computed names, arbitrary filters,
non-keyword-only dynamic kinds and comprehension-variable metadata defaults
remain open. This fact cannot supply concrete signature names to a consumer.
Literal string-list/tuple exclusion filters (`name not in [...]`) retain their
source evidence and excluded strings. Their operands are native data, so this
does not authorize arbitrary filter callbacks. Class-attribute exclusion tables
still require a current binding proof; a source initializer alone is insufficient.
The dynamic input's hashes and assumptions propagate into signature formation.

The class-use scanner can project scalar metadata reads from a directly declared,
undecorated method of an undecorated root class. Native class creation, namespace
formation, source function metadata and absence of visible class writers must
hold. Deferred methods referencing that slot keep the read open because an
implicit receiver may mutate the function before the later read. That reference
scan is separately bounded to 100,000 syntax nodes with cooperative checkpoints.
Implicit class receivers additionally require bounded class-attribute effects:
reflective writes using literal names can replace a slot without a syntactic
`cls.member` reference. Unproved classmethods and writes to the selected slot or
class layout retain the scalar-read boundary. Known unrelated writes alone do
not invalidate the read.
This projection supplies no class/function alias and does not remove any other
escape or writer: class consumers still require the complete closed-use
invariant. Inherited hooks and custom class creation remain outside this reader.

The shared `evaluation_contexts` syntax iterator records deferred-body
prerequisites separately from declaration inputs. Function decorators, defaults
and annotations remain in the enclosing phase; nested function bodies require
their containing invocations. Generator bodies additionally require resumption,
while a generator expression's first iterable expression belongs to its
enclosing phase. Coroutine and async-generator resumption are distinct. These
facts do not establish reachability, import completion, conditional-branch
selection or absence of callbacks. An empty prerequisite list does not imply
execution, and a deferred prerequisite does not authorize dropping a class-use
boundary without a call-context proof.

`source_module_fresh_class_prefix` separately bounds a new undecorated root
class's state before its first standalone module-level member call. It checks
class namespace formation, native creation, observation guards and intervening
declarations/native declaration inputs. Unknown calls, imports, class aliases,
inherited creation, custom class decoration and prior calls retain boundaries.
Its `normal_prefix_only` completion and `call_effects=unproved` do not establish
the invoked member's effects, later module state or an assess result. This fact
does not remove whole-snapshot class-use boundaries by itself.
An intervening module assignment may retain an exact, earlier, undecorated
source function declaration under another name. `function_aliases` records that
binding and its deferred body; it does not execute or validate that future body.
Unknown values, class aliases, decorator replacements and actual function calls
are not covered by this declaration-only allowance.

`source_module_classmethod_effects` composes that prefix with a direct source
classmethod's bounded call graph. Its observer inputs use
`module_call_entry`/`source_module_prefix` rather than the whole-snapshot class
use invariant. The complete current call must preserve the queried member
prefixes and class layout, including writes after the query. Unknown current
effects and earlier calls cannot borrow the prefix. These records remain
specific to module initialization: `post_module_namespace=unproved` prevents
using them as proof of all subsequent library/caller state. They do not silently
replace the existing constructor-entry or class-creation readers.
For an undecorated function in a freshly bound module root class, None
documentation can retain native documentation resolution when the only ancestor
is builtin `object` and has no matching member. The input records the fresh
module/name/qualname premise and absent native ancestor lookup. This is not a
general inherited-docstring exemption: decorated functions, changed metadata,
custom ancestry and current-call member writes keep their boundaries.

Ordinary instance-method selection may reuse bounded class-decoration records
for that specific member. Each decorator must preserve class identity and leave
the selected slot and lookup/layout protocols unchanged. A class with unknown
decoration effects remains unresolved. A fresh allocation carries the same
`class_decorations` as its constructor entry, with their source assumptions.
All decorator-written names join the receiver prefix and missing-member
namespace, including slots not declared in the class body. Such a slot cannot
be treated as an absent plain dictionary store or an unchanged source setter.

A local absolute `from` import inside a decorator can expose a
`cached_import` effect under the decorated function's preceding top-level
source imports. A relative package initialization may identify an available
source submodule. The effect records a `source_cached_import_binding`, including
the callback and decorated entry identities, exact imported aliases, import and
initialization spans, source hashes, and explicit initialized-cache/import
namespace assumptions. A separate bounded check examines the entry, callback,
exporting module and relevant package namespaces; ordinary instance/class field stores do not by
themselves change module exports. Visible module/cache writes or escapes,
function-export escapes or execution-field writes, reflective namespace access,
custom module lookup, unconfirmed exports and exhausted budgets retain
`decorator_cached_import_unproven`. The source cache is still a premise, not an
observation that initialization or the callback completed. Imported references
can be used by the existing exact source-helper binding, without inferring
arbitrary class/instance behavior or executing any imported module.
For a `from package import child` initialization witness, an existing package
attribute or custom module lookup cannot stand in for a loaded submodule. A
bounded source property-dispatch factory can supply `source_module_getattr_missing`
when the requested name is outside its finite property table. Its checked grammar
builds properties from a fresh ordinary source class, closes over a copied property
table and instance, uses the standard `functools.lru_cache(None)` protocol, and
raises builtin `AttributeError` for other names. The missing branch executes no
property getter. Class/factory identities, property names, source hashes and cache,
builtin and dispatch-table assumptions accompany the import as `package_lookups`.
Customized classes, mutable dispatch code, changed support functions, package
attribute/path writes and unsupported lookup factories keep the import boundary.

Function summaries can additionally expose bounded `keyword_checks` for an
ordinary mapping `items()` loop followed by `getattr(receiver, f"prefix{key}",
None)`, `not callable(result)` and an `AttributeError` raise. Each
`mapping_member_validation` record is marked `requires_observation`, retains
the exact function, key/lookup variables, attribute template, source hash and
lookup/guard/raise spans, and sets `runtime_rejection_confirmed=false`. It does
not prove mapping shape, receiver lookup, reachability, exception escape or a
particular argument's rejection. Nested definitions and shadowed protocols do
not acquire a caller's check. Consumers need independent call-specific facts
to discharge these obligations; this is not a static property-name whitelist.

The proof also distinguishes input functions from scalar documentation data and
restricted constructor-backed documentation caches. Source helpers use exact
ordinary bindings (including literal defaults), retain their target and binding
evidence in `effects` (`operation="helper_call"`), and are analyzed under the
same visit/recursion budget. Unknown document content is not itself a function
execution/binding write, but unknown calls and unsupported data protocols remain
issues. An import-backed helper outside the explicit source set records
`source_target`, `source_available=false` and `affected_roles`; this does not
prove that helper harmless. Standard-library source is not loaded implicitly.

For a single-inheritance source chain ending at unshadowed builtin `dict`, a
specific method can have `kind="builtin_method_binding"`,
`status="source_bound"`, `builtin="dict.setdefault"` or `dict.__getitem__`,
class/MRO source evidence, and explicit binding assumptions. This is **not** a
builtin dict shape/identity fact. Visible writes, class/method aliases escaping,
custom attribute lookup, incomplete/rebound bases, metaclasses and exhausted
class scans prevent the proof. The escape-aware check reuses the class-write
scan, its finite node allowance, and a separate query-local symbolic cache;
existing classmethod binding policy is unchanged.

Restricted documentation-cache constructions admit only inherited builtin
construction and source `__missing__` members, not arbitrary subclass
initializers, unrelated methods or unproved member-definition decorators,
defaults/annotations. Cache effects have
`target="documentation_cache"`, `impact="data_only"` and their own construction
evidence. Their `object_source` strings denote symbolic allocation sites within
this proof, not runtime identities or cross-decoration heap state.
Inherited `setdefault` uses the existing container method contract,
evaluates the default expression first, and records conditional insertion on
normal completion; unknown keys remain `element_path=["*"]`. No definite key,
insertion or returned object identity is inferred. This is a symbolic method
effect, not a second container-content model or a caller heap update. Preservation
additionally assumes `documentation_cache_not_externally_mutated`.

String `%` formatting of these caches records a `mapping_lookup` effect and
checks the source `__missing__` path with an absent-member condition. Unknown
format operands still retain a format-protocol issue while the possible cache
path is inspected; its partial effects are not an execution claim. Unknown
helpers, custom item lookup or returned values with unproved formatting protocols
prevent preservation. `helper_call` and `mapping_lookup` effects identify
analyzed source/protocol work, not purity proofs by themselves.

Outside decoration proofs, a source method's inherited `setdefault` can expose
the same binding in `FlowCall.receiver_type_evidence`, with
`target_status="builtin_method_candidate"` and a conditional `mapping_element`
effect. It invents no Python source target or container object, performs no
strong update, and retains `dynamic_method_override_possible` plus an unknown
key-protocol boundary when needed. Consumers must not treat this source-class
candidate as an established runtime receiver or ignore default-argument effects.

Opaque calls (even document-processing calls), function/receiver escape or capture,
uncertain construction/member/descriptor lookup, visible class writes, generators,
async decorators, implicit returns, loops/try/finally/complex reflection and
multiple-decorator composition retain explicit issues. Nested-definition default
and annotation expressions (including variadic annotations) cannot be silently
ignored. Unknown initializer branches do not prove a unique receiver state.
Unproven constructor/factory defaults also retain issues. No decorator/library name
is a transparency whitelist. Proofs have a 2,000-node shared visit allowance per
decoration and eight source-call frames; recursion and exhaustion retain
`decorator_effect_recursion` / `decorator_effect_budget`. Source class-write checks
reuse the existing finite scan and query cache. Decoration caches are query-local,
symbolic and keyed to the exact source definition, not caller object IDs.

Unclosed facts expose `decorator_effect_unconfirmed` on `FlowAnalysis.boundaries`.
A positive proof may refine its own decorated-caller/target boundary into an
assumption boundary, but does not remove receiver, dynamic replacement, unknown
effect or expansion/budget problems. Existing call-level identity evidence and
`identity_decorator_effects_unmodeled` remain independent.

Downstream consumers should match the exact FunctionRef and snapshot, require
the positive body/binding fact, inspect its issues/assumptions and other analysis
boundaries, and reject conflicting or unsupported composition facts. Absence of
facts or boundaries is not a preservation proof; static candidates must not be
promoted to runtime-confirmed targets. In the supplied pandas `Series.take` and
Matplotlib `FancyBboxPatch.__init__` controls, `__call__` candidates and doc writes
are exposed but construction/document helper chains remain unclosed. These
controls deliberately keep unknown body/binding status; decorator entry progress
does not establish compatibility, downstream validator behavior or repair success.

Established function-local import bindings continue through the shared bounded
module alias/reexport lookup without falling back to caller methods or unrelated
same-named functions. The imported binding and each export must be unique and
unconditional in the available source; local rebinding, conditional bindings,
cyclic exports, and ambiguous exports retain unresolved-target boundaries.
Import-source provenance can carry `import_incomplete=True` after a merge that
includes a path without the binding (including zero loop iterations), or
`import_modified=True` after an explicit attribute write. Either flag prevents
unique-target selection from that import binding.
Target resolution and binding precision are independent: a resolved fixed
signature can coexist with `binding_status="uncertain"` and unresolved dynamic
`*args`/`**kwargs` expansions, while their root provenance is still present.

Conditional expressions preserve the two value branches separately from their
test. Tuple/list destructuring records element projections; matching literal
tuple/list assignments preserve individual elements. General projections still
represent a dependency on the aggregate, not a fully resolved element type.

For/while loops compute a bounded may-flow fixed point, including break/continue
and loop else handling. Loop entry sources join normal/continue back edges until
abstract dependencies stabilize, with a maximum of 16 passes. Function summaries
include `loops` records with iterations and `converged`/`bounded` status.
Non-convergence produces `loop_iteration_limit`. One witness is retained per
dependency; this does not enumerate iteration counts or prove feasibility.
Repeated evaluation of a call site does not spend the call budget repeatedly.
Known local list/dict/set protocols include bounded `append`, `clear`, `get`,
list/dict `pop`, dict `update`/`setdefault`/`copy`, membership, deletion, and mapping-unpack merge
behavior. Variadic parameter containers start with a wildcard element root, so
passing `kwargs` as an ordinary argument preserves `kwargs[*]` provenance rather
than requiring `**kwargs` syntax. Conditional effects keep their syntactic
conditions and report `state_after="conditional"`; this does not prove branch
feasibility. Resolved, straight-line callees can expose exact
`append`, `clear`, and `nonlocal` write effects. Other heap effects remain
explicit boundaries or unknown behavior.

### Synchronous context-manager entry, body and bounded cleanup

Source-resolvable synchronous `with` evaluates managers left to right and looks
up `__enter__`/`__exit__` on the proven instance type and source MRO. A separate
implicit enter `FlowCall` uses a `:with_enter:<item-index>` ID suffix. Its
`implicit_protocol` distinguishes it from a syntactic call and records lookup,
source evidence/hashes, assumptions and `runtime_target_confirmed=false`.
Ownership call-site enumeration and schema are unchanged.

The optional `functions[*].context_managers` records the context expression,
manager sources, `as_target`, enter call/target/return/effect status and exit
candidate/effect status. `as` receives the **enter result**, not the manager's
type by default. A bounded source summary proves direct receiver/alias returns
or supported fresh constructor results. Returned values retain an enter
`call_result` endpoint, `instance_type`, assignment/return/call evidence and
`context_manager_return`: `receiver_alias` versus `return_instance`, plus an
opaque caller-instantiated `object_source`. Cached proofs remain symbolic;
different call sites do not reuse a cached caller object identity.

Body facts carry `conditions[*].context_enter` with
`completion="normal_return"`. This is a condition, not proof the context is
entered at runtime. Existing dynamic-method boundaries remain; receiver type
evidence exposes the enter-return chain as a source candidate only. Unknown or
mixed receivers/results, visible protocol/class changes, customized lookup,
decorators/descriptors and unsupported construction retain boundaries rather
than borrowing the manager type. An invalid enter binding, missing source exit
protocol or enter body with only raises does not analyze the body as a normal
path. Explicit budgets (at most 2,000 enter-proof nodes and eight nested proof
levels, within existing fact/query budgets) and recursion remain boundaries.
Complex conditional enter effects are not proved by this narrow summary.

Successful entries are cleaned up right to left, including when a later context
expression or enter fails. The failing manager does not receive an exit call.
Each cleanup witness adds an implicit `FlowCall` with suffix
`:with_exit:<item-index>:<cleanup-order>`. Its `implicit_protocol` identifies
the saved source exit descriptor/manager, exception state and source hashes;
the context/as variables are not looked up again. `incoming_exit` distinguishes
normal, return, raise, break and continue, plus a failure `origin`. The three
exception arguments are literal None on non-exceptional paths; on exceptional
paths structured `context_exception` values identify type/value/traceback and
the known exception spelling, if any. They are not concrete runtime objects.
`cleanup_order` orders these symbolic witnesses, not actual runtime events or
the source-sorted `calls` list. `exit_outcomes` exposes possible outgoing exit
kinds/exception spellings; `pending_return_sources` retains selected raw object
references (not a snapshot of final contents). `exit.executions` links cleanup
witnesses and their proof status to the entry record. Unknown incoming exits do
not bind a confirmed empty exception triple. A budget-exhausted cleanup attempt
can have `exit.executions[*].call_id=null` with an explicit budget boundary.

A bounded source execution admits lexical captures, literal truth/None tests,
constant-key builtin dict operations, proven copies/update/clear, local aliases,
nonlocal rebinding and supported try/finally. Complete executions have
`effects_status="source_modeled"` (or `source_noop`) and per-witness status;
exit effects retain source locations, heap/root facts, conditions and
`completion="normal_return"`. These describe individual operations on their
normal paths, not unconditional whole-function completion. Required-key pop
and delete preserve KeyError alternatives with the pre-operation contents.
This also applies to ordinary and annotated assignment RHS operations: a
proved absent key has only a KeyError completion, and the assignment target is
not rebound on failure. Proven present keys and safe pops with defaults do not
add a speculative key-error path; unknown key presence retains both paths.
These completion checks cover direct operations, not general nested expression
evaluation. Tuple/list/dict expressions containing calls retain
`context_exit_nested_expression_unmodeled`: per-child exceptional frames and
evaluation completion have not been proved. Their containing exit stays
`context_exit_unmodeled` with `completion="unconfirmed"`; observed child calls
and effects cannot establish a complete normal path or strong caller contents.
Call-free container construction and proven unreachable statement branches do
not acquire this boundary. This limit also applies to nested safe pop defaults;
it is not a claim that every nested operation fails.
Known truth suppresses or propagates an incoming exception; an exit raise
replaces the pending state and is passed to the next outer exit. Exit return
truth is not tested for normal, return, break or continue paths. Unknown truth
retains suppression/propagation/truth-protocol exception alternatives and
`context_exit_truth_unresolved`, invalidating unproved strong contents.

The return expression is evaluated once. Its selected object identity survives
cleanup: effects update its current contents; rebinding a local/nonlocal name
does not replace the selected object. Copies keep separate identities. Captures
are read at exit time, not manager construction. Source dependency alone still
does not prove object identity. General instance-field aliases, unknown helpers,
custom data/hash/truth/lookup protocols, unsupported control and arbitrary heap
effects remain `context_exit_unmodeled`, with `completion="unconfirmed"`.
Partially observed effects do not establish a complete exit proof. Unknown
entry/expression failure effects likewise retain explicit boundaries.

Exit execution shares existing fact/query budgets, with at most 2,000 source
nodes per exit, eight nested executions and 32 alternatives per cleanup step.
`context_exit_budget`, `context_exit_recursion` and `context_exit_path_budget`
retain uncertainty; path overflow merges/widens by pending exit kind rather
than dropping pending returns or skipping the remaining outer managers.
Unknown effects invalidate strong container exclusions/current-content claims
and receiver identities without restoring cleared input provenance. Calls in
the body keep their pre-exit facts. `AsyncWith` remains `async_with_unsupported`.

Consumers may follow enter `result_sources`, body `receiver_sources` and
`receiver_type_evidence`, binding/argument facts and normal-enter conditions.
Consumers can also follow exit `argument_sources`, `effects`, `incoming_exit`,
`cleanup_order` and per-entry `exit.executions`. They must keep these conditional
path witnesses separate and check protocol status, assumptions and independent boundaries;
`source_proven` is a conditional source-return proof, not runtime dispatch,
whole-function completion, compatibility or repair proof.

### Builtin container copies and setdefault

Bare builtin constructors and automatic builtin return summaries share one
flow-only name proof. Its outcomes are `confirmed_builtin`, `source_binding`
and `unconfirmed`; only the first enables either builtin protocol. The proof
checks lexical parameters, local/captured bindings, declarations, conditional
module assignments/imports/definitions, exception targets and visible global
writes. Definition-time expression bindings count in their enclosing scope;
method lookup skips class namespaces, and a lambda's body does not bind names
in its outer scope. Wildcard imports, replaced builtin namespaces or incomplete
module identities cannot prove a builtin. Current empty/unknown bindings also
block the proof. Global/nonlocal declaration execution is not newly modeled.

An unresolved supported builtin spelling can record
`builtin_name_unconfirmed` with `builtin_name_status="source_binding"` or
`"unconfirmed"`, source evidence and conditions. These statuses describe the
proof gap, not a selected runtime replacement. Such a call must not simultaneously
receive a builtin copy identity/effect or an automatic builtin return dependency.
This private predicate does not alter the existing `module_bindings`, MRO,
ownership or general target-resolution policies. Trusted opt-in external return
summaries retain their own explicit contract.

For a source-proven variadic capture or local builtin container allocation,
`kwargs.copy()` and an unshadowed `dict(kwargs)` retain a distinct top-level
object identity and a shallow snapshot of the **current** contents. The same
bounded rule converts proven list/tuple inputs with unshadowed `list(values)`
and `tuple(values)`; tuple-of-tuple retains the input identity. Unknown ordinary
parameters, annotations, arbitrary iterables and custom `copy()` methods do not
supply this proof. First-phase constructors accept one ordinary positional input,
without keyword or dynamic expansion binding.

```python
def root(**kwargs):
    kwargs.pop("out", None)
    copied = dict(kwargs)
    kwargs.clear()
    return fixed(**copied)
```

Here `copied` retains the open remainder with `excluded_paths=[["out"]]` even after
the original is cleared. Clearing the copy likewise does not clear the original;
copying **after** clear reads an empty object, not the original entry dependencies.
Finite mappings/sequences remain finite. Nested mutable element IDs stay shared:
clearing a copied dictionary's known list element affects the original element.
This is shallow copying, not deep copying or a general heap analysis.

The call result retains its `call_result` endpoint with `object_only=true` and
`container_object` (`identity="shallow_copy"`, `source`, `container_shape`,
`copied_from`, and optional `parameter_container`). The copy effect records input
and output object IDs, source evidence, conditions and normal completion. Uses
materialize the copied object's current elements; consumers must not substitute
the endpoint through old whole-input dependencies. IDs are analysis-local
allocation sites, not runtime object IDs. Protocol calls keep an empty source
target/candidate list and `target_status="local_container_protocol"`.

For a single proven dict identity and a constant string/integer key,
`setdefault(key[, default])` distinguishes known presence, known absence and
unknown presence **after evaluating all arguments**, including an eagerly
evaluated default expression. Known presence returns the existing element without
default insertion; known absence inserts/returns the default (implicit `None`
adds no parameter dependency). Unknown presence keeps both alternatives with
`conditions[*].mapping_membership` describing the input object's key-presence
branch. It separates the addressed key from the open remainder without closing
other keys or overwriting a possibly existing value. The effect's `state_before`
and `insertion` (`never`, `always`, `conditional`) expose this distinction;
`completion="normal_return"` does not prove the operation always succeeds.

An existing/default element receives `identity="element_alias"` only when every
selected alternative proves the same builtin container object. An unknown
existing element cannot acquire the default's shape. Source-conditional key
markers do not prove definite presence, including for a subsequent `get`.

Unsupported keys, receiver alternatives, custom objects, shadowed constructors,
invalid arity/keywords and exhausted call budgets retain boundaries. Unknown
calls or incomplete helper effects can change/escape contents: subsequent copying
retains `container_copy_unproven` rather than promoting an old finite snapshot or
exclusion to a new proof. Existing effect/receiver/expansion boundaries are not
deleted. Unsupported fresh-container helper returns, arbitrary iteration and
escape-state recovery remain outside this first phase.

Downstream consumers can inspect these additive facts on `analyze()/expand()` and
`to_dict()`, then read current `argument_sources` at the forwarding call. A copied
value's dependence on kwargs does not alone prove open keyword space: shape,
identity, element paths/exclusions, effect completion, conditions and remaining
boundaries must also be considered. PCResolve reports no compatibility or VPP
decision; consumer-side scans need their own frozen-snapshot regression.

### Ordinary-parameter dict removals

A complete straight-line helper can expose shape-constrained constant-string-key
`pop` and `del` effects on an ordinary parameter or its local-name alias:

```python
def remove_out(mapping):
    mapping.pop("out", None)

def clean(mapping):
    mapping.pop("out", None)
    return mapping

def root(**kwargs):
    remove_out(kwargs)
    forwarded = clean(kwargs)
    return fixed(**forwarded)
```

The owner-neutral effect extractor stores formal names, constant paths, dict
shape requirements and source statements only. A generic helper summary does
not acquire a builtin receiver from a name, annotation or `.pop` spelling.
Instantiation requires a unique stable source callable, complete binding,
one unprojected caller-local builtin dict identity per receiver, and a complete
supported body. All prerequisites are checked before any write is applied.
Neither decorated/dynamic methods nor visibly modified/rebound callables bypass
these guards. Literal argument expansion and explicit keyword binding may be
used when exact; dynamic expansion and multiple possible objects remain partial.
Cached summaries contain no actual object IDs and have separate function and
statement limits within the supplied analysis budgets.

The helper call's existing `effects` contain `kind="mapping_element"`, mapping
roots, constant `element_path`, operation, state, conditions, normal-completion
scope, exact binding, effect-source `evidence`, and `call_evidence`. Caller
`mapping_effects` keep the same fact, correlated by `call_id`. Removing `out`
updates the actual shared object: the open wildcard remainder acquires
`excluded_paths=[["out"]]`, while finite contents stay finite and independent
allocations remain separate. Caller branches retain conditional state. Repeated
call-site contexts joined with unknown inputs retain only `partial_context`
effects; they cannot claim unconditional final absence.

`pop("out")` and `del mapping["out"]` carry `may_raise="KeyError"` and a
`mapping_effect_exception_path` boundary. Their `completion="normal_return"`
is a postcondition, not proof that the key existed or the call succeeds.
Caller exception-handler paths do not inherit the normal-path strong update.
An unsupported/partial helper, dynamic key, uncertain receiver/binding, escape,
unknown write/call, recursion, generator, decorator or exhausted proof records
`mapping_effect_unproven` (plus `mapping_effect_budget` for truncation), not a
partial strong update. A later unproven mapping effect widens old exclusions
and key-presence markers, so an earlier pop cannot establish final absence
across an unknown write. No arbitrary new values or origins are invented.
An empty capture container still retains its parameter object root for effect
impact, even when no current element dependencies remain.

Only when every effect prerequisite is satisfied may a helper with modeled
removals and a direct ordinary-parameter/local-alias return instantiate
`container_object`. Effects are applied first; all reads of the original and
returned object see current contents. Symbolic `return_objects` then include
`requires_shapes` and `completion="normal_return"`. Existing clear handling and
identity-only endpoints prevent old content from reappearing.
`return mapping.pop(...)` instead retains the removed element's pre-write
dependency, not the mapping's object identity. Fresh `**kwargs` captures,
copies and reconstructed dictionaries are not aliases of the expanded input.
More general loops, non-literal branch-dependent helper effects/returns,
general heap writes, dynamic callable propagation and global configuration
factories remain unsupported outside the restricted extensions described above.

One-argument unshadowed `str`, `repr`, `bool`, `len`, `list`, `tuple`, and `set`
calls carry a builtin derived-result dependency. This is input dependence, not
identity or owner preservation. Arbitrary receiver methods do not inherit this
rule; external return contracts remain opt-in.

### Returned container objects

A uniquely resolved local helper can retain a proven builtin `dict`, `list`,
or `tuple` object through an ordinary parameter return:

```python
def identity(mapping):
    alias = mapping
    return alias

def root(**kwargs):
    mapping = identity(kwargs)
    mapping.pop("out", None)
    return fixed(**mapping)
```

With complete argument binding, the helper call keeps a `kind="call_result"`
endpoint whose `container_object` records the original caller-local object ID,
builtin shape, returned parameter, and source function. Its value `evidence`
includes input, alias assignment, return, and invocation sites. Function
`return_objects` summaries hold only symbolic parameter identities: actual
object IDs are instantiated per call, never cached across inputs or analyses.
Object IDs are opaque analysis-local references, not runtime addresses.

The downstream `pop` uses the existing `local_container_protocol`, records
`out` removal against the correct roots, and retains the open remainder with
`excluded_paths=[["out"]]`. `clear` and `update` act on the same object; existing
exact helper effects can also consume that reference. Materialized returns
and argument sources carry the current element dependencies alongside the
endpoint. A cleared container retains an object endpoint but has no old element
dependencies. Elements included inside a new literal container retain their
outer paths and current state.

Consumers of `FlowAnalysis`, including downstream detectors, must distinguish
three independent facts: a dependency root, a builtin container shape, and
shared object identity. `object_only=true` marks the returned object endpoint,
not a content dependency. Do not follow that endpoint through the helper's
pre-mutation argument sources to restore deleted elements. Use the separately
materialized element roots, exclusions, `effects`/`mapping_effects`, conditions,
and boundaries; `trace_parameter()` already observes this distinction. Source
evidence and object identity remain available even when the elements are empty.
These facts do not make compatibility or rejection decisions.

The proof supports ordinary-parameter direct returns and straight-line
local-name aliases, with already proven builtin input objects. Fully modeled
constant-key dict removals and existing clear effects can precede that return
only when their receiver constraints and bindings are satisfied. It may inspect
the helper body at depth one without publishing an expanded body. Separate
proof-function and statement limits use the supplied function/call budgets.
Uncertain binding, unknown shapes, decorated/dynamic targets, generators,
branch-dependent or implicit returns, projections, derived values, recursion,
and unmodeled writes, escapes or calls do not establish object identity.
Visible writes to a helper callable (including its local aliases) prevent
instantiation of its return-object proof. Merged call contexts containing an
unknown object result retain `value_incomplete=true`; an earlier known result
cannot turn all iterations into a proven container protocol.
`container_return_unproven` records the reason in `detail` and affected inputs;
proof exhaustion additionally records `container_return_budget`.

In particular, `def recapture(**mapping): return mapping` creates a new capture
dictionary; equal origins do not make it an alias of the expanded input.
Copies and finite reconstruction are likewise not restored as the open original
container. This narrow proof leaves such helper results unresolved rather than
inventing their object state. Arbitrary helper mutation summaries, tuple-return
slot identities, and general heap/escape analysis remain outside this subset.

This implementation supports named functions, direct lambda values, local
callable aliases, explicit imports and simple
re-exports, positional/keyword/default binding, parameter aliases, expressions,
ordinary assignments, if/else merges, try/except/else/finally, explicit returns,
lexically nested definitions, direct closure bindings, definition-time nested
defaults, literal argument expansion, path-sensitive variadic captures, and
bounded cross-call return substitution. Builtin static/class descriptors,
nominal `super()` calls, and a narrow statically returned replacement
decorator are resolved when their definitions are unambiguous. Unknown dynamic
argument expansion remains a `dynamic_argument_expansion` boundary while
independent explicit keyword bindings are retained.

Unbounded loop reasoning, general/async context-manager exits, starred destructuring/heap writes, escaping
closures, general receiver binding, complex multiple inheritance, and dynamic dispatch
are unsupported or partial. Unsupported statements stop that path and produce a boundary; this
can leave only a partial function summary. C/Cython and external implementation
boundaries remain unresolved. Effects outside the exact local summaries remain
unknown; discarded results therefore do not prove absence of side effects.
Recursion records a boundary rather than unrolling forever.
For fully available base classes, inheritance lookup follows Python's C3 order.
If a class in that chain is decorated, a selected method is only a source
candidate and carries `decorated_class_candidate`.

Missing targets, unsupported constructs, depth limits, and budget cutoffs are
explicit `boundaries`. Boundaries produced while evaluating an expression or
assignment add `affected_scope` and `affected_values`; roots include a parameter
or capture name and an `element_path` when known. `affected_scope="none"` means
the modeled boundary expression has no tracked input root, while `unknown`
preserves uncertainty. Source parse/read failures additionally distinguish
static import reachability from the selected entry; `entry_relation="unrelated"`
means no static import path was found, not that dynamic loading is impossible.
For an import-reachable failed source, `unaffected_values` lists entry parameters
that are never read in the entry body and thus cannot flow into it through an
ordinary call. This exclusion is withheld when local reflection (`locals`,
`vars`, `eval`, `exec`, or frame-local access) is visible. The source boundary
remains `affected_scope="unknown"` for other values.
`trace_parameter()` returns `unknown` when no path is
found, rather than claiming a negative proof. Consumers must not prune unknown
edges as no-flow. The initial budgets bound distinct summaries and collected
call sites, not the number of all possible runtime contexts. Complete path
enumeration and a public selected-chain query are outside this contract.

Ownership can later consume verified flow evidence, but value dependence alone
does not imply owner preservation (for example, conversion through `str`).

## Exception paths and nested functions

### Guarded string receivers and evidence performance

Within a positive, unshadowed `isinstance(value, str)` branch, direct name
receivers support a derived receiver-to-result dependency for `split`, `rsplit`,
`strip`, `lstrip`, `rstrip`, `startswith`, and `endswith`. The target is marked
`python_protocol`; `string_subclass_override_possible` records that an
overriding subclass method is not ruled out. This is a conditional builtin
implementation summary, not exact runtime dispatch. Reassignment discards the
old refinement and derived operations do not automatically retain it. Unknown
receivers do not receive contracts just because their method names match.

`partition` and `rpartition` receive a three-slot result contract when the
receiver has a guarded or trusted `str` shape. Each output slot derives from the
receiver. Syntax such as three-target unpacking does not itself establish the
receiver type, so the same call on an unconstrained parameter remains unresolved.

Resolved generator functions summarize `yield`/`yield from` values as iterator
elements. The unshadowed one-argument `next()` protocol projects one such
element. Creating a generator does not apply its body effects; scheduling and
general iterator state are outside this summary.

Evidence extraction indexes UTF-8 source lines and caches snippets by source
span. AST column offsets are byte offsets, including for Unicode identifiers.
It no longer rescans the entire module for each piece of evidence. Deep expansion
can still cost substantially more than depth one; call budgets and iteration
limits remain relevant, and terminal rendering of large evidence output can add
latency. Use `--json --output result.json` to avoid terminal rendering costs.

Normal completion of `try` enters `else`; raised exits are dispatched to possible
handlers. Potential expression exceptions retain the environment before the
statement, rather than using the final environment of the entire try body.
Explicit known exception names exclude unrelated known builtin handlers;
unknown exception types and custom inheritance are conservatively considered.
This is not a complete exception-type system. `finally` executes over pending
normal, return, and exceptional exits. A return or raise in finally replaces
the pending exit; an ordinary assignment does not change a previously evaluated
return value.

Nested functions are resolved in lexical order. Their free variables use
`capture_bindings`, separate from formal arguments. Captures use the available
call-time environment; nested defaults are captured at definition time. These
facts support direct local invocation, not arbitrary escaping closure objects.

## Constructor fields, containers, and recursive return queries

A direct constructor assignment such as `self.mapper = Mapper()` can supply a
candidate for `self.mapper.resolve(...)`. The current rule requires a unique
field write, a direct top-level assignment in an undecorated `__init__`, and an
available class and method definition. Conflicting writes and known dynamic
attribute hooks reject the candidate. Calls expose
`target_status="constructor_field_candidate"` and a
`constructor_field_assumption` boundary with assignment evidence. This is
conditional on normal initialization and dispatch; it does not prove the runtime
class of every possible receiver. Existing dynamic dispatch boundaries remain.

Local literal and variadic parameter containers have allocation identities, so aliases share modeled
contents. Supported effects include list `append`/`pop`, container `clear`,
dictionary item assignment/unpacking, dictionary `get`/`pop`/`update`, mapping
membership and deletion. Dictionary keys are
part of whole-container results but excluded from value lookup; later exact-key
writes mask matching wildcard paths. `mutation_flows` records appended value
dependencies separately from the call's return: `append` returns `None`.
An unambiguous clear removes content dependencies; an ambiguous receiver uses a
weak update. Known dictionary keys select matching values and suppress a default
only when the key is known to be present. Unsupported local container methods
report `container_effect_unknown`. Exact straight-line local callees can apply
parameter-based append/clear effects and direct `nonlocal` assignments. This is
not a general heap or alias analysis: arbitrary nested mutable objects, escaping
aliases, conditional effects, and other callee side effects are not fully modeled.

Conditional expressions merge the possible container effects of both branches;
short-circuit expressions preserve the effects of evaluated prefixes. A pending
return retains the local container identity through `finally`: appending or
clearing changes its returned contents, while rebinding the local variable does
not replace the previously selected return object. Dictionary `get` retains a
call-result endpoint and exposes its selected receiver/default dependencies in
`return_dependencies`.

Return dependencies can carry `output_path` (the containing result element) and
`projection` (the selected input element). These preserve selections through
expanded calls. For example, if `pair(x, y)` returns `(x, y)`, then
`a, b = pair(x, y); return b` carries `y` to the return without also carrying `x`.
Unknown indices remain conservative; general sequence operations and shape
inference are not complete. Literal string `join` consumes iterable element
dependencies. Positive string guards in short-circuit `and` expressions can
refine subsequent operands.

`trace_parameter()` computes return dependencies over the functions already
present in the snapshot using a bounded fixed point. This supports recursive
parameter permutation and nested return selection; it does not expand additional
source functions. Query results include `summary_status` (`converged` or
`bounded`) and `summary_iterations`. The solver retains one evidence witness per
abstract dependency, with limits of 32 iterations and 2,048 dependencies per
summary. Recursive container nesting can keep growing and reach these limits.
In that case the query adds `return_summary_limit` to its own boundaries without
mutating the analysis snapshot. `converged` means convergence of the modeled
dependencies, not completeness of Python semantics or exhaustive path evidence.
An empty result remains `unknown`, not a proof of no flow.

For the repository example:

```python
analysis = FlowAnalyzer(project_root="src").analyze(
    FunctionRef(module="pcresolve.ownership.resolve.project_source_tracing",
                qualname="ProjectSourceTracingMixin.trace_symbol"),
    max_depth=1,
)
for call in analysis.find_calls(
        callee_name="self.module_mapper.resolve_module_name"):
    print(call.target, call.target_status)
for call in analysis.find_calls(callee_name="tops.append"):
    print(call.mutation_flows)
query = analysis.trace_parameter("symbol")
print(query["summary_status"], query["return_paths"], query["boundaries"])
```

Boundary counts depend on revision, expansion budgets, and available sources.
Successful builtin/local container protocol classifications are not themselves
boundaries; genuine assumptions and truncations remain visible. Identical
boundary records are deduplicated. More than one distinct boundary may still
refer to a single call. Ownership classification is unchanged by these value-flow
features.

## Optional trusted return summaries

Opaque calls are not assumed to forward their arguments. A consumer can opt in
to a documented return dependency when it has independently verified one:

```python
analyzer = FlowAnalyzer(
    project_root=root,
    return_summaries={
        "vendor.wrap": {
            "parameters": ["data"],
            "returns": [{"parameter": "data", "relation": "contained"}],
            "provenance": "Consumer-verified vendor.wrap contract, version 1",
        },
    },
)
```

This is an illustrative contract, not a bundled rule for any actual library.
Keys are exact module-qualified imported callable names. The initial contract
format describes ordered positional-or-keyword parameters; advanced signatures
are not supported by this format. A contract is used only when a concrete body
target is unavailable and the callable has not been rebound. A resolved body
takes precedence. Relations are `direct`, `derived`, or `contained`; combining
paths preserves containment unless a derived operation is present.

Contracts are copied into `inputs.return_summaries`, and each dependency carries
the supplied provenance in its evidence. PCResolve does not verify these claims.
`return_dependencies` on the call exposes the applied contract. Missing body
definitions remain boundaries even when such a contract supplies a return
dependency; a contract does not make the implementation available for expansion.
Changing contracts requires a new `analyze()` snapshot before expansion.

## Optional trusted parameter shapes

Source code does not always contain enough information to select a builtin
protocol. A consumer can attach a reviewed shape contract to a defined function:

```python
analyzer = FlowAnalyzer(
    project_root=root,
    parameter_shapes={
        "url_excerpt._splituser": {
            "parameters": {"host": "str"},
            "provenance": "Reviewed CPython _splituser input contract",
        },
    },
)
```

Keys are exact `module.qualname` definitions. Contracts and provenance are
copied into `inputs.parameter_shapes`; affected function summaries expose their
`parameter_shapes`. The current protocol consumer recognizes `str` for the
documented string methods above. Other nonempty shape names are retained as
provenance without changing value-flow semantics. PCResolve does not
verify the supplied claim. Changing it requires a new analysis snapshot before
expansion.

## Source updates and resource limits

An API entry may select a plain function captured by a module/class assignment,
including chained aliases whose original name is subsequently deleted.
`inputs.entry_alias` describes lexical definition selection (`source_reference`),
not runtime attribute binding. It records the requested selector, original
function, assignment spans, source hashes, activation conditions and source
assumptions. Visible replacement, function-object writes, namespace reflection,
definition-time calls, customized class lookup and unresolved bases stop this
bounded selection. Lookup/chain budgets raise an explicit `ValueError`.
Conditions on the original definition remain coverage boundaries.

An unshadowed, singly bound `bool(value)` exposes
`implicit_protocol.kind=builtin_scalar_truth`. Its exact-input precondition is
limited to builtin None/bool/int/float/str/bytes, with completion and absence of
effects conditional on that precondition. The record contains the call span,
source hash and `runtime_input_confirmed=false`. An unknown object may invoke
user-defined truth methods and does not satisfy this model. Consumers must
establish the exact input from their own query, rather than infer it from the
protocol's presence.

An unshadowed, singly bound `len(value)` similarly exposes
`implicit_protocol.kind=builtin_container_length`, with exact builtin
dict/list/tuple/str/bytes/set/frozenset input types. It does not infer that an
unknown parameter has one of those types. The source call/hash, exact binding,
conditional completion/effect scope and runtime-unconfirmed status remain explicit.

Function summaries may expose `cached_local_imports` for finite absolute
from-imports whose source module was already imported unconditionally before
the containing function's definition. Unique source exports and ordinary module
namespace syntax are checked. Each record retains initialization/import evidence,
path conditions and source hashes. `bound_on_normal_cached_import_return` is
conditional on the initialized module cache and source namespace bindings being
preserved, the standard import binding, and no external import hook or indirect
module mutation. It neither observes import success nor declares arbitrary module
execution harmless. Visible cache writes, dynamic exports, relative/new imports,
wildcards and exhausted checks supply no such record. Consumers must preserve the
premises and apply the explicit imported-name bindings; source ownership is unchanged.

The optional `builtin_exact_callability` obligation records an unshadowed
`callable(x)` with one positional input. A consumer must establish one of the
listed exact, noncallable builtin types; the conditional result is false, with
no custom protocol or effect. Unknown objects, subclasses and source callable
instances do not discharge this obligation. Its dependency is on the input
object's type only, not the contents or element presence of a container. This
does not establish that the original call returned normally at runtime.

The internal caller-input reader can inspect an exact top-level call `SourceSpan`
through `SourceStore`, retaining its content hash, imported target reference,
binding/evaluation spans and JSON-safe primitive/list/tuple literals. The scope
is argument reads on a normal, bounded module prefix; it does not establish that
the client reaches the call or that the imported implementation executes.
Opaque calls, mutation, conditional prefixes, namespace customization, ambiguous
positions and exhausted node/literal budgets retain boundaries. Nested alias
copies count toward the literal budget. No client module is imported or executed.
These internal facts are not yet part of the ordinary flow query or an implicit
runtime-value/default assumption; a consumer must separately match its call and
source binding before using them.

`expand(result, call_id, isolate=True)` returns only the selected callee's
incoming context rather than merging it with the parent snapshot. The additive
`inputs.expansion_context` records the exact incoming call, caller, target and
parameter facts. The parent remains unchanged. A recursive edge can start one
bounded context; recursion below it and ordinary expansion still retain their
existing cutoffs. Unknown inputs do not become closed callable targets.

Module dispatch can also read a bounded dict comprehension of the form
`{prefix + name: globals()[name] for name in NAMES.keys()}` when `NAMES` is a
prior literal dict, its keys name unique prior undecorated source functions,
and the names, key dict and result table have no visible writes or escapes.
Only finite string concatenation is evaluated, without executing source.
Unknown filters/iterators, reflective namespace uses, rebinding and shadowing
stop this proof; more than 64 entries or the source-walk limit emits
`generated_dispatch_budget`. Existing target candidates and provenance carry
the resulting source alternatives, without asserting runtime dispatch.

For a closed set of undecorated module source functions, an unshadowed
`isinstance(value, str)` has a false `source_function_isinstance` protocol fact.
Other values retain their existing boundaries; arbitrary user protocols are
not assumed harmless.

In the default mode, the analyzer processes edits by rereading every selected
file. It reuses syntax/index facts from unchanged documents and rebuilds changed
file facts. Semantic contexts, effects and return summaries remain query-local.
Import-root changes, unavailable sources and changes with identical size/mtime
are checked against the actual source version. For fixed snapshots, create
a new analyzer after editing any primary source file.

Function summaries optionally expose `mapping_key_accesses`. A `key_local`
footprint lists every syntactic access to a `**kwargs` capture when all of them
are fixed string-key subscriptions, membership tests, `get` or `pop` calls. It includes
the function identity, source hash and individual source spans. Whole-container
use, non-key-local mutation, aliases, dynamic keys, nested capture and visible frame/namespace
inspection prevent this fact. Empty read sets produce no footprint. This bounded
source property assumes no external frame introspection; it does not prove
control-flow reachability, successful completion, or compatibility. Consumers
may use disjoint keys to establish non-use of an individual captured element,
while retaining those limits. The ownership schema remains unchanged.

Function summaries can also expose `mapping_return_transfers`. These conditional
facts describe a keyword capture copied by `update` into a fresh local dictionary
that is returned at one final return statement. A bounded dictionary field path
and source spans identify the transfer. Later field accesses are conservatively
listed as excluded keys; whole-mapping escape, rebinding, dynamic paths, captured
aliases and visible reflection prevent the fact. The summary assumes standard
builtin dictionaries and no external frame introspection. It never establishes
normal completion (`normal_completion_proven` remains false), or classifies a
concrete argument. A consumer needs independent completion evidence before using
the conditional retention fact as an actual consumption witness.

Function summaries optionally expose bounded `container_predicates` obligations.
These locate formal-parameter truth tests, string-key membership and lexically
unshadowed builtin `len` comparisons with integer constants. For Boolean
expressions, only the definitely evaluated first operand is described. Each fact
includes source identity, predicate and guard spans, source hash and operation
details. Its status is `requires_observation`: `predicate_completed` and
`container_type_proven` remain false. The producer asserts neither execution,
runtime container type, argument origin nor a consumption verdict. Consumers
must obtain those facts independently. Nested named scopes and expressions
outside the bounded grammar are excluded; budget exhaustion returns no partial
set. The stable ownership contract remains unchanged.

`mapping_attribute_transfers` optionally describes a constructor's direct,
top-level assignment of its keyword capture into a first-parameter attribute.
The capture must have exactly one syntactic use, excluding aliases, copies,
other capture accesses and nested stores. The fact records source identity,
store span, attribute and hash. Its `requires_observation` status leaves
`store_completed` and `returned_instance_retention_proven` false. It does not
establish runtime attribute protocols, constructor selection, normal completion
or retention in an actual returned instance; those require independent evidence.

Optional `capture_rejection_guards` locate a formal container's truth test,
possibly as the last operand of an `and` expression, followed by one direct
raise of an unshadowed builtin `TypeError` or `ValueError`. Only a constant
message is supported. Source identities, guard/presence/raise spans and hashes
describe the obligation; `guard_completed` and `runtime_rejection_confirmed`
remain false. A consumer must independently establish exact builtin dictionary
type, original element provenance, actual true-guard completion and the escaping
original-call exception. The source fact alone establishes no rejection.

Class namespace formation distinguishes an ordinary native function result from
preservation of the original method body. Bounded source wrappers and literal
decorator factories may establish the former while leaving both method identity
and future execution unproved. Supported factory operations interpret finite
source literals, default `functools.partial`/`wraps`, and native `inspect`
signature/parameter metadata. No target function or factory is executed. Visible
namespace replacement, execution-slot/closure-cell writes, escaped metadata
capabilities and open immediate effects prevent this proof. Native registry
stores require a unique source builtin dictionary and source stores with native
function keys. Query-local caches retain failed proofs and reset on reindexing.

These internal construction facts only discharge the class-definition obligation.
They do not authorize a decorated constructor or method's original body. A
factory can also describe an unchanged `*args, **kwargs` forwarding path and its
maximum positional-count condition; that path remains an unconsumed obligation,
and other wrapper paths stay unmodeled. It uses the final closure bindings and
excludes source `nonlocal` rebinding of the wrapper. Class formation additionally
supports `property(getter, setter)` from preceding undecorated functions and the
imported standard `contextlib.contextmanager` construction protocol. Accessor,
generator and wrapper bodies remain deferred and need independent execution
proofs when selected by a query.

Class formation also admits a native `staticmethod` around a literal
`functools.lru_cache` construction and a literal `re.compile` pattern attribute.
The stdlib namespace audit accepts both explicit calls and bare decorator
invocations, while rejecting entry-point replacement or exposure, private
module capabilities and unknown construction arguments. Regex validation uses
host stdlib on literal data only, under explicit target-stdlib premises. These
facts describe normal construction returns and native descriptor/data kinds;
they do not prove that a cached method body is read-only, that its arguments
cannot escape, or that a later method invocation completes.

Optional `native_callable_metadata_queries` describe bounded source scalar
queries under explicit native-function/method input protocols. Native signature
length and documentation-prefix queries require callback-free metadata
resolution; they do not grant arbitrary Python objects those properties. The
complete selected body must use only supported local data operations. The
summary separates source writes/exposures from possible native cache-key
retention, and describes result kinds without inventing concrete values.
Standard metadata protocols also audit source-visible builtin dependencies of
their stdlib implementation. An unparsed primary module leaves them unconfirmed.

Class creation may instantiate such a template under `callable_metadata_queries`
for a fresh, undecorated function owned by the new class, before its class
decorators. The query entry requires independently guarded native class/member
lookup. Signature metadata is initially native; documentation lookup currently
requires a literal string and the explicit source-docstrings-preserved premise,
so inherited-documentation callbacks are not presumed safe. Source observation
guards protect the invocation and possible cache retention. Pending writes to
the queried member invalidate the proof. Deferred lambda/function bodies never
count as reached queries. Native scalar result kinds may participate in finite
branches, retaining both possible effects rather than guessing a result. All
query, input, entry, source-version and observation premises propagate through
the creation-hook and constructor facts.

Optional `native_class_metadata_observers` retain a conditional proof of a whole
source observer construction and query. The bounded subset follows one private
receiver's class-reference/data fields, source instance helpers, native cached
scalar queries, prefix-filtered metadata enumeration and fresh string-only
containers. It analyzes zero/one symbolic loop iterations under an invariant
that rejects mutation of the traversed container, loop-carried name rebindings
and receiver-field stores within loops. Class references may remain only in
explicit private receiver fields; returning or storing them in result data, or
passing them to an opaque operation, supplies no observer proof. Cache retention
stays separate. Native regex failures and scalar predicates imply neither a
concrete answer nor completion of the original query.

The template requires exact native class metadata, callback-free metadata result
kinds, source observer-member bindings and a single private-query lifetime.
`owner_binding.status=requires_source_member_bindings` explicitly retains the
unproved runtime member-lookup obligation; declaration syntax does not discharge
it. Publishing the template removes no receiver/callee boundary and cannot make
a constructor available on its own. Native source iterability dependencies keep
the same separate versions and explicit opt-in as other source-protocol proofs.

Native `isinstance`/`issubclass` class-operand checks can additionally use an
identity-only class-decoration premise. Each normal synchronous decorator return
must be the unchanged input reference; source rebinding, nested nonlocal writes,
pattern binding, open resolution and observer capabilities prevent the proof.
Literal partial factories and guarded source callable instances are supported.
Shared instances require independent alias/use and class-layout guards; their
original constructor is insufficient when an alias, bound method, receiver or
class projection can escape. All source, use and alias passes are bounded and
charged to cooperative analysis limits. Exhaustion yields no partial identity
proof. This premise leaves decorator effects unmodeled: it neither preserves a
constructor slot nor authorizes the original method body, and cannot replace
the independent class-decoration write-effect proof.

Function-decoration effects separately recognize assigning an exact builtin
string or `None` to an input function's `__module__`. The `module_metadata`
attribute-write record names the builtin protocol, value shapes and unchanged
execution fields, with `runtime_write_confirmed=false`. It adds the explicit
`builtin_function_module_attribute` assumption. This does not model reads of
the changed metadata by the eventual function body; those remain independent
value-flow obligations. Other slots, unknown value types and escaping/unknown
decorator operations continue to block preservation.

Internal dependency-source readers keep separate obligations for export-list
construction, module binding paths and actual function execution binding:

- `ExportListResolver` reads bounded literal list/tuple export constructions,
  including concatenation and selected native list updates. Imported module
  inputs may be independently checked; a construction fact never proves the
  final callable namespace.
  A direct child wildcard import in a package initializer may also supply the
  child's implicit parent-package module attribute. This has a separate
  `implicit_parent_submodule_attribute` binding premise. Visible competing
  bindings, deleting the attribute, wildcard name collisions, parent-module
  exposure, dynamic namespace capabilities and module-registry/layout writes
  keep that premise open; a cached import cannot repair a replaced attribute.
  An ordinary sibling import outside a package initializer supplies no such
  local binding. Callable namespace audits track these implicit aliases too.
- `SourceBindingResolver` follows named reexports and independently constructed
  wildcard exports in source order. A later unknown wildcard import leaves an
  open binding; a later definite binding may replace an earlier unknown value.
  Finite `if` paths retain their source conditions. Missing-attribute paths are
  distinct from unknown bindings and from paths with a possible module
  `__getattr__`. Its unique declaration reference is conditional on normal
  module completion and successful attribute lookup. It proves neither
  decorator identity nor original-body preservation.
- `SourceProtocolResolver.iterability()` independently checks the complete
  source shape of a Boolean `try: iter(argument)` / `except TypeError` helper,
  builtin bindings, function-object exposure and decorator execution effects.
  For an input whose exact metaclass is native `type`, it records the handler's
  Boolean result and absence of input mutation. Establishing that input type
  remains a consumer obligation. No function or library name determines this
  result. Source conditions, supporting hashes and explicit assumptions remain
  attached to the fact. An explicitly injected analysis adapter supplies the
  execution-binding checks; this reader never imports the flow adapter, and
  absence of that provider yields no protocol proof.

These private readers use explicit filesystem import roots, capture fresh source
versions and never import target code. Cycles, competing declarations, dynamic
namespace writes, unsupported effects and exhausted budgets yield no proof.
Dependency lookup does not automatically enlarge `FlowAnalyzer`'s explicit
source set, nor does a standalone helper fact authorize constructor selection.
By default, the bounded class-creation call graph consumes this protocol only
when its complete supporting source set is already selected. The explicit
`FlowAnalyzer(..., support_source_protocols=True)` option permits independently
audited dependency protocol sources from the supplied import roots. Their
versions appear separately in `inputs.supporting_source_sha256`; they never
enter `source_files`, the primary `sha256` map, ownership or the flow naming
scope. Analysis and expansion reread these versions; a change requires a new
analysis. Ambient primary files have a separate finite module limit from the
dependency binding reader, while both share the syntax budget. The protocol
namespace guard follows both function and relevant module aliases, and rejects
an exposed module that could replace its helper. It independently requires
ordinary native class creation, ancestor decorator identity, stable helper
lookup and the actual implicit classmethod receiver. Reached native queries
are recorded under `native_type_queries`, with their source call sites,
Boolean results, primitive-binding evidence and helper protocol facts. Only a
proved Boolean result may remove an unreachable branch from this effect-only
analysis. All helper assumptions propagate to the hook and constructor facts.
This neither executes the helper nor preserves future method bodies.

Class escape scanning distinguishes a lambda's global name lookup from a
retained closure cell. A future call through a global class name does not by
itself store that class in the lambda object. Real captured class values,
defaults, returned classes, future call arguments and future namespace writes
remain separate escape/write evidence. Lambda parameter shadowing is retained
when inspecting those future operations.

A metadata helper's member binding may carry `private_query_results` when an
outer expression uses the data returned by `Helper(class_input).query()`.
The checked private receiver lifetime, observer body and frame/GC guard project
out only the helper class used as a constructor callee. Constructor arguments,
separate class arguments, retained instances and all source writes remain
subject to escape checks. This query-local projection does not replace the
shared escape cache. Its source spans, conditional observer template and
observation assumptions remain attached to the member binding. In particular,
it does not discharge the input class's native metadata preconditions or prove
an actual class-creation invocation of that observer query.

Function summaries may additionally expose `source_wrapper_forwarding` for a
bounded literal decorator factory. This retains the native wrapper construction
fact and its `forwarding` obligation: the original source function, the same
`args`/`kwargs`, a source forwarding call and an optional maximum positional
count. The count includes an actual implicit receiver. Paths above the maximum
remain unmodeled; the wrapper's `__signature__` is metadata, not its execution
signature. `identity_status=replaced` and `body_binding_status=unmodeled` remain
unchanged. A call may retain its nominal original target with an
`identity_decorator_effects_unmodeled` boundary. Consumers must independently
discharge the invocation condition before interpreting that original body.

Optional `AnalysisLimits` apply to `FlowAnalyzer.analyze()`:

```python
from pcresolve import AnalysisLimits, AnalysisLimitExceeded, FlowAnalyzer

analyzer = FlowAnalyzer(
    project_root=root,
    analysis_limits=AnalysisLimits(max_seconds=60, max_work=1_000_000),
)
```

The CLI equivalents are `--max-seconds`, `--max-work` and `--max-memory-mb`.
They are separate from `--max-functions` and `--max-call-contexts`. Crossing a
resource limit raises `AnalysisLimitExceeded` instead of returning an incomplete
analysis as complete. Checks are cooperative, not hard process limits. They do
not cover serialization or later `trace_parameter()` calls on the result.
