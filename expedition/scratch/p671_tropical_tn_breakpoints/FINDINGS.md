# P671 × E6 × Karp — Exact-Q Tropical TN Breakpoints B(A) Probe (2026-12-15)

**Verdict: 91/91 checks PASS** (`verify_p671_tropical_tn.py`, exact `int`/`Fraction`, 0 floats, 0 bare asserts, 0.28s; 3× `-I -B` / `-I -O -B` / `-I -B -W error` bit-identical `P671_TN_CERT.json`, `all_checks_passed: true`).
Paper: 2610.06887 "Spectral Equality for Tropical Totally Nonnegative Matrices: Dominant Cancellation and Newton Polygons". Convention: `A_ij = c_ij t^w_ij`, degrees at `t→∞`, `B(A)` = upper-hull slopes of `(k, deg e_k)` with multiplicity.

| Family (monomial entries) | B(A) | deg e_k classical = tropical | tie covers (e_1..e_n) |
|---|---|---|---|
| TP_rank1_LW3 (full LW coeff matrix, r=(0,1,3), c=(3,1,0)) | {3,2} | (0,3,6,8) ✓ | 2,2,6 |
| TP_rank1_LW4 | {4,3} | (0,4,8,11,14) ✓ | 2,2,12,24 |
| TP_rank1_LW5 | {5,4} | (0,5,10,14,18,22) ✓ | 2,2,18,72,120 |
| Jacobi4_TN (diag 4t³..7t³, off t²) | {3} (mult 4) | (0,3,6,9,12) ✓ | 4,6,4,1 |
| Vandermonde3_TP (x=(1,2,3), w=(1,2,4)) | {8,2,0} | (0,8,10,10) ✓ | unique |
| Cauchy3_TP (x=(1,2,3), y=(1,2,4), D-scaled) | {9,5,2} | (0,9,14,16) ✓ | 1,2,6 |
| TN_asym2 [[t³,t⁸],[1,t⁷]] | {7,3} | (0,7,10) ✓ | unique |
| LW3_bidiag_TN (L(2t,3t²)·D(t,2t³,t²)·U(t,2t²)) | {7,3,1} trop | (0,7,10,**6**) vs trop (0,7,10,**11**) ✗ | 1,2,3 |

**Test 1 — positivity vs signed cancellation.** Theorem verified: *globally TP monomial* ⇒ every 2×2 minor's two products tie in degree ⇒ `W_ij = r_i + c_j` (rank-1, checked) ⇒ ALL cycle covers tie yet `deg e_k = trop e_k` with positive leading coefficient (TP coefficient matrix blocks cancellation) — equality survives maximal ties (120 covers at e_5 of LW5). **Signed witness (same W):** `A_pos` from TP coeff `[[1,½,¼],[½,1,¾],[¼,¾,1]]`, r=(0,1,2), c=(3,2,0): `e_1 = 2t³+t²`; flip (1,1)→`−t³`: `c1+c2 = 1+(−1) = 0` at `b=3 ∈ B(A)={3,2}`, `e_1 = t²`, classical point (1,2) strictly BELOW tropical (1,3) — E6 `W-V` phase-erasure separation reproduced over Q. **Naive TN claim FALSIFIED:** LW3_bidiag_TN has `det = 2t⁶` but trop-perm 11; the three tied degree-11 covers cancel exactly `48−24−24 = 0` (zeros in support break rank-1 valuations; LGV positivity lives in path families, not permutation covers).
**Test 2 — Karp dual + Puiseux.** Every tropical slope of every family = max cycle mean of a principal submatrix, certified by exact Bellman–Ford potentials in Lean orientation `u_i − u_j ≤ w_ij − λ` with zero-slack critical cycle; non-trivial potentials witnessed on TN_asym2 (λ=7: u=(−1,0), tight loop at 1). Standalone reproduction of `KarpBellmanFordDual.lean` 4-node ring: λ=3/2, v=(0,−1,−½,½), 2v+2=(2,0,1,3), all cycle means ≥ 3/2, zero-slack cycles (0,2),(1,2),(0,3). **Puiseux at 2-way tie:** `[[t⁴,t²],[t³,t⁴]]` (TP on [2,∞)), `e_1 = 2t⁴`, B={4} mult 2; exact split `t⁴ ± t^(5/2)` verified by substitution t=z² (λ=z⁸±z⁵ roots of λ²−2z⁸λ+z¹⁶−z¹⁰): correction exponent **5/2**, half-integer gap 3/2.
**Test 3 — Law 5.** (i) P671 tropical spectral radius ↔ `KarpBellmanFordDual`: **EXACT_ISOMORPHISM** (valuation layer; max cycle mean = LP dual, verified). (ii) P671 B(A) equality ↔ E6 Faulhaber bend 11-vs-12: **STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION** — same Legendre–Fenchel hull-slope operator on Σ_trop, opposite outcomes: R_{>0} cone forbids leading cancellation (equality) vs F_p residue cancellation drives the bend (strict inequality, W-V). (iii) Identifying the two as one operator: **REJECTED_VOCAB_SMUGGLING** — erases the sign/residue datum; signed witness and TN counterexample show equality dies when signs or support-zeros are admitted.

**Hashes (SHA-256):** `verify_p671_tropical_tn.py` `9d308aca689ca42da992a804be51100f0f8162f69ee19e7eb20c4ed067af0a7b`; `P671_TN_CERT.json` `c8ce6736105e4ff4dba39161bb68438eaa02d7cac077994a5f23bcbc40f7c0af` (3× identical, cmp=0).
