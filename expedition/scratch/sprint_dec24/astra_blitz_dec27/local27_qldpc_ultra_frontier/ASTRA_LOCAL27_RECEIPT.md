# Fifteen exact CSS capacity improvements

The [study](deliverable/README.md) compares all 8,910 [board entries](https://qecchallenge.com/) on 27 December 2026, all 92 earlier codes and arbitrary eligible direct sums. Every gain remains positive when the other fourteen new codes are admitted. The 396-qubit triple already occurs at weight twelve. Its new weight is five.

| Code | w | Prior k | Gain | Gain with peers | kd²/n |
|:--|--:|--:|--:|--:|--:|
| 352, 32, 11 | 5 | 12 | +20 | +20 | 11 |
| 396, 36, 11 | 5 | 14 | +22 | +4 | 11 |
| 432, 48, 16 | 6 | 24 | +24 | +24 | 256/9 |
| 448, 56, 15 | 6 | 24 | +32 | +8 | 225/8 |
| 464, 58, 15 | 6 | 24 | +34 | +2 | 225/8 |
| 480, 60, 15 | 6 | 52 | +8 | +2 | 225/8 |
| 486, 54, 16 | 6 | 52 | +2 | +2 | 256/9 |
| 496, 62, 15 | 6 | 52 | +10 | +2 | 225/8 |
| 390, 78, 14 | 7 | 48 | +30 | +30 | 196/5 |
| 410, 82, 14 | 7 | 50 | +32 | +4 | 196/5 |
| 440, 88, 14 | 7 | 50 | +38 | +6 | 196/5 |
| 470, 94, 15 | 7 | 52 | +42 | +36 | 45 |
| 480, 96, 14 | 7 | 66 | +30 | +2 | 196/5 |
| 456, 118, 16 | 8 | 90 | +28 | +28 | 3776/57 |
| 464, 120, 16 | 8 | 92 | +28 | +2 | 1920/29 |

The best weight-six and weight-eight scores are 28.4444 and 66.2456. The [mechanism study](WHY_PEEL.md) covers 1,679,340 assignments and 862 single-coordinate alternatives. Capacity comparisons allow listed upper bounds in full. Worldwide priority remains open.

C++17 at `-O3` and an independent Python search proved all 30 minima by branching on odd checks. Both witnesses are explicit for every code. The C++ run without symmetry visited 4,710,211,472 nodes. All three Python modes agreed byte for byte. Both implementations rejected all 136 corruptions in each mode.

Lean 4.37.1 with Init only verified ranks, dimension, commutation, weights, 1,074 translated witness positions and structural search lemmas. Numerical exclusions use the executable searches. All 254 theorems passed the audit. Fifteen use no axioms. The rest use only propext, Classical.choice and Quot.sound.

Both `lake build --wfail` and fresh verbose kernel replay of CyclicChecks returned 0. The formal run peaked at 1,097,788 KiB sampled resident memory. The strict duplicate check in `verify_apros_gate.py` returned zero failures and zero warnings.

All 60 files passed the checksum test in place and after extraction. The [challenge export](challenge-codes.zip) contains fifteen schema-valid records with anonymous attribution. No submission was made.

* [SHA256SUMS](deliverable/SHA256SUMS) has digest `78d1e35b4bbb4a391f1e9fe69f5b163fff5f142f3d433190d5334dfa99f47b3a`.
* [Study archive](deliverable.tar.gz) has digest `e876a4258726f80d58ec21faeed672fc9be5ca6b88c13c2582535963b526d072`.
