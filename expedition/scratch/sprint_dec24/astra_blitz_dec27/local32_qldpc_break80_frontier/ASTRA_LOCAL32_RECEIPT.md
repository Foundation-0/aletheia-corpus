# Fourteen exact CSS capacity improvements

The [study](deliverable/README.md) compares the 8,910 CSS entries on the [QEC Challenge](https://qecchallenge.com/) on 27 December 2026, 107 earlier codes and unrestricted direct sums. Each gain survives adding the other thirteen codes. Neither the (n,k,d) nor the (n,w,d) triples recur in the inputs.

| Code | w | Earlier k | Gain | Gain with peers | kd²/n |
|:--|--:|--:|--:|--:|--:|
| [[484,44,12]] | 5 | 16 | +28 | +28 | 13.09 |
| [[506,46,12]] | 5 | 16 | +30 | +2 | 13.09 |
| [[528,48,12]] | 5 | 16 | +32 | +2 | 13.09 |
| [[572,52,12]] | 5 | 50 | +2 | +2 | 13.09 |
| [[616,56,12]] | 5 | 54 | +2 | +2 | 13.09 |
| [[720,60,13]] | 5 | 20 | +40 | +40 | 14.08 |
| [[612,68,18]] | 6 | 32 | +36 | +36 | 36.00 |
| [[590,118,16]] | 7 | 66 | +52 | +52 | 51.20 |
| [[610,122,16]] | 7 | 68 | +54 | +4 | 51.20 |
| [[620,124,16]] | 7 | 70 | +54 | +2 | 51.20 |
| [[630,126,16]] | 7 | 72 | +54 | +2 | 51.20 |
| [[640,128,17]] | 7 | 72 | +56 | +56 | 57.80 |
| [[608,156,18]] | 8 | 150 | +6 | +6 | 83.13 |
| [[616,158,18]] | 8 | 150 | +8 | +2 | 83.10 |

Thirteen codes fit within 640 qubits. Weight five reaches 144/11 there and 169/12 at 720. Both weight-eight scores exceed 83. These are capacity comparisons at fixed budgets.

The [family study](deliverable/WHY_PEEL.md) bounds distance by 12 for 7,074,620 weight-five shift tuples through length 640. The smaller windows gave no gain among 33,044 square lattice choices at weight four or 1,226,035 shift tuples at weight six.

C++17 at `-O3` and independent Python searches used odd checks, disjoint supports and cyclic symmetry. Each [matrix file](deliverable/data/codes/) includes minimum X and Z witnesses. Both distances equal d. All three Python modes agreed. Both programs rejected 174 corruptions per mode.

Lean 4.37.1 with Init alone checked commutation, weights, ranks, dimension, witnesses, exact fractions and search rules. The executables proved the numerical lower bounds. Of 268 theorems, 14 use no axioms. The rest use subsets of propext, Classical.choice and Quot.sound.

Both `lake build --wfail` and fresh verbose kernel replay of CyclicChecks returned 0. Formal peak sampled resident memory was 1,696,588 KiB. The strict duplicate check in `verify_apros_gate.py` gave zero failures and zero warnings.

All 59 files passed in place and after extraction. The [challenge archive](challenge-codes.zip) holds fourteen schema-valid files with anonymous attribution. No submission was made.

* [SHA256SUMS](deliverable/SHA256SUMS) has digest `e7e3ad48f5ff312d47f1debaa2d5a325da0992f7d8bea645f3f5b6637ddaa8e1`.
* [Study archive](deliverable.tar.gz) has digest `af8a155a8c51b072deb54e3774dd33caa36bd2dd4904b39a14ee2137091a42a0`.
* The challenge archive has digest `4bd414f1ea94a308029eec7b5877b37565d3f8bb5ed0d62b8be7a46cca84e23c`.
