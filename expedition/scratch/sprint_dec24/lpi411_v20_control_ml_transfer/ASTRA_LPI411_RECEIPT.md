# Stage 2 control transfer verification receipt

The sealed package is in [deliverable](deliverable/README.md) for review before publication. No push or pull request was made. Everything ran locally with `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=4` and `PYTHONDONTWRITEBYTECODE=1`. The study uses no external weights, network access or third-party Python packages.

## Proofs

| Check | Result |
|---|---|
| Companion source parity | All 34 modules matched the original SHA-256 manifest and source bytes. The companion remains unchanged. |
| Lean 4.37.1 | `lake build --wfail` passed from a clean directory with zero warnings. |
| Fresh kernel | `$HOME/.local/bin/leanchecker --fresh Transfer` passed. All 41 project objects matched the root import closure. |
| Named theorems | 796 reused (516 theory and 280 certificate verdicts) plus 44 new across six files, for 840 total |
| Independent `#print axioms` | 840 reports matched 840 names. Eighteen reused and zero new proofs were axiom-free. The other 822 used only `propext`, `Classical.choice` and `Quot.sound`. |
| Environment | 4,601 constants checked and 34 compiler copies outside the logic identified |

The [proof transcript](deliverable/lean_replay.txt) matched the second clean build and replay.

## Paired experiments

Each of 25 contrasts used 16 paired seeds. Lower scores won. The 400 pairs gave 205 left wins, 130 right wins and 65 ties. Exact two-sided sign tests with rational Holm adjustment rejected 18 of 25 nulls at `1/20`. Eleven favoured the left and seven the right. Seven remained unrejected.

The [oracle](deliverable/oracle_replay.txt) independently checked all 12,945 rows in 11 tables. The checker rejected 11 copies with one altered value each. The extra observer reading after the first shock update verifies recovery at step two. It is outside the locked scores. All 400 pairs and all 25 summaries matched their original bytes after adding that reading.

All four Python scripts produced identical outputs under `-I -B`, `-I -O -B` and `-I -B -W error`. The [mode record](deliverable/mode_checks.json) contains digests for all tables and both program outputs. The syntax tree audit found zero bare assertions and only standard library imports.

## Publication checks

| Document | Strict apros with duplicate detection |
|---|---|
| README.md | 0 failures, 0 warnings |
| FINDINGS.md | 0 failures, 0 warnings |
| CONTROL_ML_TRANSFER_REPORT.md | 0 failures, 0 warnings |

The inventory contains 70 files. [SHA256SUMS](deliverable/SHA256SUMS) covers all 69 other files. All 69 passed `sha256sum -c SHA256SUMS` after the full replay. No build or bytecode caches, compiled objects, HTML files, host paths, em dashes, internal identifiers or assistant names were found.

Manifest SHA-256 is `da1f1d33cfb82d8b6e1051bfc695e04275c955a3c8c2f4b2f287cc772cfec9cb`.

N0 covers established control and statistical results. N1 covers the specific transfer proofs and tests. The synthetic CPU-only cases provide no evidence about large pretrained language model weights or GPU wall-clock speedups.
