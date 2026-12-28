# Seven improved survey entries

[Small Ramsey Numbers, revision 18](https://www.cs.rit.edu/~spr/ElJC/ejcram18.pdf) gives the first five intervals in §3.1, Table IIIa, p. 16, and the last two in §6.3.3(a), p. 64. Write $J_m=K_m-e$.

| Target | Survey | Certified lower | Gain |
| --- | ---: | ---: | ---: |
| $R(J_5,J_8)$ | 66 to 91 | 67 | 1 |
| $R(J_6,J_7)$ | 66 to 124 | 67 | 1 |
| $R(J_5,K_8)$ | 69 to 117 | 71 | 2 |
| $R(J_5,J_9)$ | 69 to 136 | 71 | 2 |
| $R(J_5,K_9)$ | 75 to 169 | 76 | 1 |
| $R(C_4,K_4,K_4)$ | 52 to 66 | 53 | 1 |
| $R(C_4,C_4,K_4,K_4)$ | 87 to 177 | 88 | 1 |

Six matrices give seven comparisons. The 70-vertex matrix works twice because $J_9$ contains $K_8$. The [literature search](deliverable/SOURCES.md) found no matching or stronger published lower bound. Priority remains unconfirmed.

Two separate results, $R_3(K_{2,3})\ge20$ and $R_3(K_{3,3})\ge32$, have no individual lower entry in the cited tables. Neither counts as a gain. The [search](deliverable/SWEEP.md) found no further two-colour biclique improvement. [Four fixed Paley graphs resist adding one vertex](deliverable/WHY_PEEL.md).

All nine [theorems](deliverable/lean/Ramsey.lean) use Lean 4.37.1 with Init only and zero axiom dependencies. The clean warnings-as-errors build and fresh replay of Ramsey both exited 0. Peak sampled memory in the clean proof checks was 999,068 KiB.

The C++17 verifier and both independent Python verifiers in three modes gave seven byte-identical outputs. All 63 symmetric changes and 48 format errors were rejected each time, totalling 777 rejections. Reconstruction and proof inputs agree for all eight matrices.

The strict duplicate and prose gate passed all four public Markdown files with zero failures and zero warnings. [Verification log](deliverable/verification.txt)

All 47 checksums passed in place and after [archive extraction](ramsey-extensions.tar.gz).

[SHA256SUMS](deliverable/SHA256SUMS) digest
`ac4aa15f261f73ad9ac2da0aa0d34ce47eba1f045e9fdda8609672cc6066dbfd`

Archive SHA-256
`f98623b3aab67c75ec59d1198edd71dc1d9fd288e1e952aa8d0f790f0836fa72`

[Study and replay](deliverable/README.md)
