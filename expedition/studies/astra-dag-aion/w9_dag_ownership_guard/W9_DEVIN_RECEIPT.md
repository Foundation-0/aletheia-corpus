# W9 Pass 2 verification receipt

Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Python 3.14.8.
All commands ran from the W9 track root. The two Python programs are unchanged.

## Lean certificate

`DAGGuardCert.lean` has 118 public theorems, no private theorems, and no
explicit imports. `VerifyAxioms.lean` prints all 118 once, in source order.
`axioms.log` contains 118 matching records: **118 `[]`, 0 nonempty sets**.
Neither `propext` nor `Quot.sound` is needed.

| Command | RC | Stderr | Result |
| --- | ---: | ---: | --- |
| `lake build` | 0 | 0 B | Both default targets; 0 warnings |
| `lake env lean VerifyAxioms.lean > axioms.log` | 0 | 0 B | 6,710 B of axiom records |
| `lake env leanchecker --fresh DAGGuardCert` | 0 | 0 B | Fresh kernel check passed |
| `lake env leanchecker --fresh VerifyAxioms` | 0 | 0 B | Fresh kernel check passed |

`execWave_permutation` covers workers that read the state left by their
predecessors. Disjoint writes preserve the next worker's owned reads; this
justifies swapping adjacent workers. At a shared key, the collision theorem
instead gives both distinct last-writer values. The CAS proof shows that the
losing stale proposal leaves the winner's log unchanged. The scaling results
include the exact retry ceiling and the two-way `n log n` gate
`24 * b <= a + b * k`.

## Python reproducibility

The generation run and all three isolated check runs produced stdout
byte-for-byte equal to `w9_results.json` (2,126 B, including the final LF).
The common SHA-256 is
`e7919ca0550221d0dd203f0a585814b63a6fa5571bb207a6171ab2d20acdca1c`.

| Command | RC | Stderr | Result |
| --- | ---: | ---: | --- |
| `python3 -I -B verify_w9_dag_guard.py` | 0 | 0 B | Snapshot generated |
| `python3 -I -B verify_w9_dag_guard.py --check` | 0 | 0 B | Exact match |
| `python3 -I -O -B verify_w9_dag_guard.py --check` | 0 | 0 B | Exact match |
| `python3 -I -B -W error verify_w9_dag_guard.py --check` | 0 | 0 B | Exact match |
| `python3 -I -B test_w9_dag_guard.py` | 0 | 0 B | 16 tests passed |

## R5 results

These are finite oracle results; the universal claims are in the Lean certificate.

| Check | Observed result |
| --- | --- |
| Ownership and paths | 676 disjoint static patch cases, 64 local worker-table cases, 384 sequential wave executions, 64 shared-key collisions, 225 ordered prefix pairs |
| Plan and graph | The witness passed the naive guard and failed both ownership and dependency checks. Of 4,096 loopless labelled graphs, 543 were DAGs; all 1,536 topological executions on those DAGs agreed with their reference order. |
| Phase and control | 388 of 512 graph/phase assignments met the no-skip condition; 1,772 walks checked. All 600 prefixes of 120 control-message orders matched the control oracle. |
| Concurrent commits | Seeds 901-912, 2,400 traces, 14,400 accepted intents, 26,006 rejections, 2,400 rebase pairs, **0 lost updates** after the quiescent retry drain |
| Scaling | 6,656 retry cases; 136 linear cases at factor 8; all 112 positive quadratic cases rejected at factor 64; 4,380 of 7,000 `n log n` cases within the cap |
| Negative controls | All 9 rejected: prefix-equality bypass, unframed read, hidden three-cycle, identical-content replay, missing claim epoch, same-epoch last-resume-wins, one extra retry, acyclic phase skip, and same-level-only ownership checking |

The source and evidence checks found no banned Lean constructs in the
certificate, no bare Python assertions, no CRLF text, and no host-home path
literals. After verification, only path labels in two generated Lake traces
and one generated setup JSON were made portable; the compiled modules,
`axioms.log`, and `w9_results.json` were not edited.
