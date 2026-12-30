# CliffordT Lean PR receipt

UTC: 2026-12-30T04:04:08Z

## Publication

- Repository: `Foundation-0/math0`
- PR: [#499](https://github.com/Foundation-0/math0/pull/499)
- State at final check: OPEN
- Base: `main`
- Branch: `feat/clifford-t-fixed-width-arithmetic-lean`
- Commit: `e15f901b4b0854b6278a8710b258288081872fee`
- Study: `studies/clifford-t-fixed-width-arithmetic-lean/`

- Files in PR: 49, all inside the study directory
- Cross references in the PR body: `#498` and `#494`
- Bundle SHA-256: `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`

## Staging verification

All Lean commands ran serially under the shared lock with `LEAN_NUM_THREADS=4`, `MemoryMax=8G`, and `MemorySwapMax=0`. GPU memory was 2 MiB before the runs.

| Check | Result |
| --- | --- |
| Clean `lake build CliffordT` from empty `.lake/` | RC=0, 73 jobs, 0 warnings |
| `lake env leanchecker --fresh CliffordT` | RC=0 |
| `lake env lean dev/Axioms.lean` | RC=0, 13/13 declarations use only `propext`, `Classical.choice`, `Quot.sound` |
| `lake env lean dev/Statements.lean` | RC=0, five headline signatures confirmed |
| `lake env lean dev/Neg.lean` | RC=0, 17/17 controls rejected |
| `lake env lean dev/NegComparator.lean` | RC=0, 7/7 controls rejected |
| Negative controls total | 24/24 rejected |
| Literal checker in three Python modes | RC=0, empty stderr, byte-identical stdout, 13/13 checks |
| Regeneration checker in three Python modes | RC=0, empty stderr, byte-identical stdout, 27/27 files identical |
| `sha256sum -c SHA256SUMS` | 48/48 OK, 0 failed |
| Artifact hygiene | No `.lake/`, `.olean`, `.log`, `__pycache__`, or host paths in the commit |

Literal stdout SHA-256: `fefc1cd5c8f19417d463068b455c1b3f4e43c003bd5281ddf2bad93d77cd0fb8`.

Regeneration stdout SHA-256: `83cbcf33e06b7da86eb0d685997f47b0fcaf44c29936f923de63715995da3b8d`.

## Independent fresh-clone verification

The fresh clone was at commit `e15f901b4b0854b6278a8710b258288081872fee` and had no `.lake/` directory before the build.

| Check | Result |
| --- | --- |
| `sha256sum -c SHA256SUMS` | 48/48 OK, 0 failed |
| Clean `lake build CliffordT` | RC=0, 73 jobs, 0 warnings |
| `lake env leanchecker --fresh CliffordT` | RC=0 |
| Final remote file audit | 49/49 paths inside the study, no forbidden artifacts |
| Final live PR body versus staged body | Byte-identical |

The fresh-clone requirement covered checksums, the clean build, and independent kernel replay. The axiom, statement, negative-control, and Python audits above were run in the staging clone.

## Prose gates

| Artifact | Failures | Warnings |
| --- | ---: | ---: |
| Staged `README.md` | 0 | 0 |
| Staged `lean_receipt.txt` | 0 | 0 |
| Actual commit message | 0 | 0 |
| Staged PR body | 0 | 0 |
| Re-fetched live PR body | 0 | 0 |

The final live PR body also passed the duplicate-reference and strict gates.

## Cleanup and scope

Both the staging clone and the fresh clone were deleted completely at 2026-12-30T04:04:08Z. Verification logs and PR metadata were kept outside those directories.

The theorems cover the five literal gate lists. They do not establish optimality, other widths, or general circuit families. T depth uses the specified clock rule for the given gate order. Exact amplitude equality includes global phase, with zero extra ancillas and zero measurements.
