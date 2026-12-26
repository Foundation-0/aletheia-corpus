# Continuous Brillouin stability
[PR #14](https://github.com/Foundation-0/verge/pull/14) · [technical update](https://github.com/Foundation-0/verge/pull/14#issuecomment-7658723385)
Commit `b422c9a18c282e6933b99b51443a0f3564487e34` on `feat/multicell-prestress-stability`.
[GitHub CI](https://github.com/Foundation-0/verge/actions/runs/49019031674/job/150775959518) passed all checks on this head.
Tether 7/50, stresses 3/5 and −1/4 give K(q) = (cos q − 3/5)² − 1/50.
At 0, π/2, 2π/3, π the values are 7/50, 17/50, 119/100, 127/50. At (3+4i)/5, v=1 gives −1/50.
First failing N=6 at π/3. For u=(2,1,−1,−2,−1,1), energy −3/25 and quotient −1/100.

| Screen | Released | False stable / 500 | Median / p95 ms |
|---|---:|---:|---:|
| 1 cell | 500 | 300 / 500 | — |
| 2 cells | 458 | 258 / 500 | — |
| 3 cells | 398 | 198 / 500 | — |
| 4 cells | 370 | 170 / 500 | — |
| All four | 339 | 139 / 500 | — |
| C11 Weyl + exact replay | 200 | 0 / 500 | 0.3662605 / 1.411702 |
| Exact Python Weyl | 200 | 0 / 500 | 0.5381415 / 1.809697 |
| Degree-2 Gram | 200 | 0 / 500 | 0.1232065 / 0.196477 |

Both replayed 200/200, agreed on all 300 least failing periods, and matched 8,193-angle eigensolves and exact real trials.
Median proof sizes were 20 B Weyl and 118 B Gram. Depth-20 chain gap ≈7.2323×10⁻¹¹, degree-2 Gram gap 0.
Two-variable degree-1 gap √2−1, degree-2 gap 0. At m=5/4, Weyl 494 B / 53.141190 ms and Gram 3,878 B / 2.424835 ms.
Every bar has positive rest length and axial tangent. Search exhaustion gives no release. A zero at an irrational phase can have no finite failing period.
CPU-only, WEIGHTS=0. Parallel tests and benchmarks 49.51 s, 54.958 s including fresh Lean. Peak child RSS 798,504 KiB under a 1,440 MiB group cap.
Three isolated modes agreed. Strict C11, ASan/UBSan, prior physics checks, 65/65 empty Lean axioms and fresh replay passed.
Aletheia safety scan passed with zero leaks, host paths, bare assertions or bytecode caches.
