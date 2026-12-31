VERDICT: PASS | P0:0 | P1:0 | P2:5

| Severity | Location | Defect | Concrete repair |
|---|---|---|---|
| P2 | `REPORT.md:295` | Wrong section number. The coincidence with the relative bound is credited to "§6" of De Laat–Machado–de Oliveira Filho–Vallentin. The arXiv version (1812.06045v2) has only §§1–5; the statement is in §5.1.2 (after Thm 5.5) and §5.2. The publisher version was behind a login and was not read. | Cite §§5.1.2 and 5.2, or confirm the numbering in the published version. |
| P2 | `REPORT.md:291`, `REPORT.md:295` | Relevant prior work is missing. (i) De Laat–Machado–de Muinck Keizer, arXiv 2211.16471, §6 plots several bounds for N_{1/7}(n), and says las3 improves the LP bound at a=7, n=13 (17 to 16). (ii) 1812.06045 §5.2 reports numerically that Δ6 = Δ3 for n ≤ 3a²−16 (n ≤ 131 at a=7). That bears directly on the T4 row, which calls four-point relaxations a "separate question". | Add both to N0 and qualify T4. Cite Barg–Yu Table 3 (1/7, n=30: 75) as the public baseline. |
| P2 | `REPORT.md:14,16,188,217,284,297,309` | The report is not self-contained. The "comparison manuscript" has no title, author, identifier or hash. "The brief", "SOP-22b" and "SOP-27" are internal references. An outside reader cannot check the d=32 source correction or the "Old" column's attribution. | Identify and hash the manuscript, and remove the internal labels. Phrase the main improvement as 75 to 74 against the relative / three-point bound. |
| P2 | `mutate_c5_3pt_sdp.py:103-124`, `REPORT.md:309` | "83/83" overstates mutation strength. About eleven mutants only alter an expected constant or pin (e.g. `ledger-hash`, `local-hash`, `rank-pin`, `block-pin`, `atoms-pin`, `tail-pin`, `summary-total`, `margin-minimum`, `miss-multiplicity`, `truncate-ledger`, `degree-pin`), so their kills are automatic. Of 19 extra mutants I ran, 9 survived. All 9 weaken a guard that the valid data passes: the full-span test, the U, D and K inequalities, the C sign test, eigenvalue positivity, the `ones >= 0` filter, the negative-trace budget and the x ≤ 5/2 test. | Report pin mutants separately. Add negative-control inputs that each guard must reject. |
| P2 | `verify_c5_3pt_sdp.py:346`, `run_r4.py:103-118` | (i) `seidel.label` tests (1−e)+(n−1)e = 1+(n−2)e, which is always true. (ii) The runner compares only the 27-row table with the verifier, so the tables at `REPORT.md:5-12`, `99-105`, `190-193` and `249-256` are unguarded prose. I found no wrong value in them. | Build the averaged label matrix explicitly, or drop the check. Extend `check_report` to the other tables. |

No mathematical error was found. None of the P2 items affects a theorem.

## 1. Execution

* `sha256sum -c SHA256SUMS.txt`: 5/5 OK, before and after the audit.
* `run_r4.py --check`: `R4 PASS | 6 isolated runs | 27 table rows | 83/83 exact kills | 5 hashes`.
* I also ran both programs directly in all three modes. Output was identical across modes and matched the receipt hashes (`12736e27…` verifier, `71aa1fc3…` mutator).
* The verifier has no `assert`, float literal, float cast or true division. Proof arithmetic is `int`/`Fraction`.
* The snapshot was not modified and no `__pycache__` was created.

## 2. Theorem 1: correct

**By hand**

* Dual: w = R−1 = −1/P_2^d(1/a). The free-antipode identity R−M/2 = (w/2)A_2 + (R/2)(1−p_{−1}) holds. The cap follows from A_1 and A_3, because P_3^d(1/a) < 0 exactly when d+2 < 3a².
* Primal: b, q ≥ 0 exactly when d ≥ a (so d = a gives b = 0, which is allowed). Also b+q = R−2 and B_1 = B_2 = 0. At d = a²−2 the denominator is a²−d = 2, so there is no hidden division by zero.
* Triple masses c²hb/4 and c²hq/4, pole values (Q_k = 0 for k > 0), the rank-one cardinality block and the switched-anchor Schur complement are all correct.
* Tail: the Laplace representation, the moments of Z, and the monotonicity in |t| and m are correct. One bound L therefore covers every degree j ≥ 6.

**By independent code**

* I rebuilt the triple distribution from line orbits and signs, evaluated the kernels by an explicit non-recursive formula, and tested PSD by all principal minors. All 80 pairs (a,d) tested passed for representative and doubled codes. They cover a = 5 and a = 7 for every admissible d, and selected d (endpoints included) for a = 9, 11/2, 101/20 and 60. Degrees ran to 7–9.
* I re-expanded the polynomial certificate separately. Term counts 46, 36, 62, 114, 67 and all five coefficient sums match, every coefficient is positive, and the three zero polynomials vanish.

**Floors.** The integer floor exceeds the proved bound in exactly 16 dimensions: 14, 19, 20, 22, 23, 24, 26, 29, 30, 31, 32, 33, 36, 38, 39, 40.

## 3. Theorem 2 and the infinite family: correct

* The formulas for L_1, L_2, the variance and cubic identities and the norm bound were rederived. Over all 1,353 pairs I recomputed the minima 4809/19456 and 548828/961, and the tail minimum 28031/196992.
* Both matched spectra have the stated traces.
* Family: u = 1 would make a−1 and a+1 both powers of two, which forces a = 3. So u ≥ 3 for every odd a ≥ 5. Then 8 ≤ h_2 ≤ (a²−1)/3, which gives a ≤ d ≤ a²−2 always. R = du is odd. Equality would force the even eigenvalue a(u−1) with multiplicity d ≥ 2, but S mod 2 has characteristic polynomial x(x+1)^{R−1}. Parity therefore beats the SDP optimum by at least one line.
* Checked numerically for all 9,998 odd a from 5 to 19,999. First cases (a,d,R): (5,17,51), (7,33,99), (9,65,325), (11,113,1695), (13,161,3381).

## 4. Theorem 3, N_{1/7}(30) ≤ 74: proof correct

**(a) The 32 spectra are exhaustive**

* 75·20 = 1500 > 48·29 = 1392, so 75 lines must span R^30 and the rank is exactly 30.
* 2·charpoly((S+7I)/2) is integral at odd order. This follows from the rank-one update and the vanishing of odd alternating minors mod 2. After removing the factors at x = 0, 1, the remainder p is an integer polynomial. Irrational and higher-degree eigenvalues are therefore included as roots of p; none are assumed away.
* I re-enumerated with a different algorithm. Each next coefficient is bounded by the critical values of its antiderivative, not by the report's RMS bound. Floats only proposed padded ranges; acceptance used exact Sturm chains. I searched degrees 1 to 8, although the AM–GM test allows only 1 to 5.
* Result: 32 factors, with multiplicities identical to the shipped ledger. Degree counts are 1:2, 2:2, 3:17, 4:10, 5:1.

**(b) Subset argument, checked line by line**

* M = 77I+4S−S² ≡ 3J (mod 4) after the even-degree switching. M² = 32M+(14I+2X)Q. Q+G = G(2X−I)². Q_ii > −7, because equality would need (G²)_ii = 119 while it is 123.
* Q_ii = 5133−4t_i, with t_i of constant parity, so all diagonals agree mod 8 and the common residue is 1 or 5. The congruences were also tested on random Seidel matrices of order 75.
* The largest negative eigenvalue magnitude is about 17.02, below 18.
* Residue 5: t ≥ 375, 335, 287 for k = 0, 1, 2, against maxima 303, 303, 279. For t = 327 the factor is (2X−1)(X²−3X+1). The product matrix has a single nonzero eigenvalue 17 but must have positive odd diagonal entries, so its trace is at least 75.
* Residue 1: M ⪰ −(2/5)Q_+ needs x ≥ 5/4 on x > 1, and XQ ⪯ (5/2)Q_+ needs x ≤ 5/2. Both hold for all 14 spectra. Every inequality direction is right. The margin is (6/5)ℓ² − (40+72k/5)ℓ − 90k, increasing on the ranges used. Its minima are **630** at (k,ℓ) = (0,45) and **318/5** at (1,48).
* My group counts and maxima match the report: 8/315, 6/291, 4/303, 10/303, 3/279, 1/327.

**(c) Comparison rows**

* My enumeration reproduces all 15 spectrum counts, including 2, 3, 1, 44, 32, 0 for d = 29, 31, 32, 36, 38, 40. The arguments P, C, K, U, D and Z were each checked by hand and are valid.
* d = 29: traces 45 and 57, both below 69. d = 31: 24 profiles each, minima 8, 32, 26. d = 36: every trace is below 8712. d = 38: all 32 spectra are excluded. d = 40: no spectrum.
* **d = 32:** 89 is certified (90 is excluded by route D: 450 > 90). The report gives feasible moments at 90 and a formal order-89 spectrum passing its tests, and 88 is correctly left open. I could not check what the comparison manuscript itself says, because it is not in the snapshot.

## 5. Novelty and scope

* Claims are limited to N_{1/7}(d). No unrestricted N(d) claim and no optimality claim at 74 is made.
* Barg–Yu Table 3 lists 75 for angle 1/7 at n = 30, so 74 improves that published value.
* I found no earlier exclusion of 75 lines. arXiv 2611.34855 exists; its v1 treats cosine 1/7 only at d = 10 and 11. My search was limited: I did not find a las2 or las3 value for d = 30, and did not recompute one. `N2_provisional` is the right label.

## 6. Limits of this audit

* The primal PSD check by explicit matrices covers finitely many degrees and pairs. The all-degree claim rests on the polynomial certificate and tail bound, both verified separately.
* This is an audit by one reviewer, not a formal proof-assistant verification.
* Scratch files in `/tmp` were deleted.
