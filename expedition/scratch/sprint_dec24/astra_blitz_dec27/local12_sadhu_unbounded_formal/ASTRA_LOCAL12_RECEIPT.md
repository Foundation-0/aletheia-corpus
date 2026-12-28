# Local verification receipt

[Findings](deliverable/FINDINGS.md) and [proofs](deliverable/REPORT.md) accompany the [sealed archive](quadratic-defect.zip). The grid is settled at 215 of 216 points. There are 202 equalities and 13 failures. The remaining interval is 141 to 142 for z(10,31;3,3).

Lean proves the requested matrix bounds, including z(10,25;3,2) = 100, the endpoint equivalence and the quadratic lower bound. The additional exact family is z(10,64+36j;3,6+3j) = 311+180j for all nonnegative j.

The report proves that the gap divided by m² tends to 2/105 using Keevash's decomposition theorem. That construction and the stronger Witt minimum gaps of 11, 13, 15 and 17 are written proofs. Lean verifies the Witt lower bounds 2, 4, 6 and 8 and all 792 multiplicities.

| Check | Outcome |
|---|---|
| Lean 4.37.1, Init only | Clean build, 23 jobs, fresh replay of Defect passed |
| Proof source | No gaps, custom axioms or native decisions |
| Two independent integer audits | All six runs passed, including altered inputs |
| C++20 at O3 | 23 seeds rechecked |
| Strict prose checks | Three passes with zero failures and warnings |
| SHA256SUMS | 35 of 35 passed on disk and after extraction |

Archive SHA-256 is `7d33d881a7d2fe60044c797e52a4db6554d8561ea1086e6424b56f1116c6e851`.
