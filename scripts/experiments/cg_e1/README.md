# CG-E1 · Unresolved Callsite Classification and Impact Analysis

These offline scripts target PCResolve 4ecf5b5 on Windows with Python 3.13.9.
They do not change the public analyzers. Run from the repository root in an
editable installation. The experiment uses psutil and an isolated Code2Flow 2.5.1.
Use a fresh reports/cg-e1 directory for each replication.

The primary checkout is ../sources/pandas-0.21.0. The previous inventory is
reports/callgraph-804815f/files.sha256. Other inputs are installed requests 2.32.5,
Flask 3.1.2 and scikit-learn 1.7.2. Keep the versions and source hashes fixed.

```powershell
$d = 'scripts/experiments/cg_e1'
$libs = 'pandas','requests','flask','sklearn'
python -m pytest tests/experiments/cg_e1 -q
python -B "$d/capture.py"
foreach ($lib in $libs) { python -B "$d/classify.py" $lib }
python -B "$d/summarize.py"
python -B "$d/impact.py"
python -B "$d/probes.py"
python -B "$d/control.py"
python -B "$d/control.py" batch
python -B "$d/ownership_run.py" pandas pandas/core/dtypes/
foreach ($lib in $libs) { python -B "$d/ownership_run.py" $lib }
python -B "$d/join.py" pandas_subset pandas_chunks requests flask
```

Run join.py with any additional successful library name, including pandas.
Preserve failures alongside subset runs. Never pool subsets with full-project
results. For each complete run, inspect missing files and coordinate coverage.
The 26 disjoint chunks intentionally lose cross-chunk imports.

In a separate shell with code2flow 2.5.1 importable, run the following.
The sklearn control raises an upstream assertion on binary expression callees.

```powershell
$d = 'scripts/experiments/cg_e1'
python -B "$d/capture_c2.py" pandas requests flask
python -B "$d/capture_c2.py" sklearn
python -B "$d/compare.py" pandas requests flask
python -B "$d/samples.py"
python -B "$d/review.py" pandas_chunks_
Copy-Item reports/cg-e1/cache/owner_review.jsonl reports/cg-e1/cache/chunk_review.jsonl
```

Read the samples before assigning independent review decisions. Keep labels in
the local report only. The archived decisions.txt, targets.txt and chunk_labels.txt
use one line per decision group, with zero-based space-separated IDs or ranges,
a verdict and the review rationale separated by vertical bars. Only reuse labels
after checking the sample identities and order. Run review.py with no arguments
for the U and pair reviews. Run owner_review.py pandas_chunks_ chunk to expand
the ownership sample and tables. For a successful full run, pass an empty prefix
to review.py and owner_review.py and use the owner file stem for the latter.

The evidence tables use source-relative POSIX paths and four AST offsets.
An admitted edge is a static experiment hypothesis. It is never a ground-truth
label. Source review is model-assisted, with unresolved judgments kept separate.
See the local report for methods, input manifests, controls and limitations.
