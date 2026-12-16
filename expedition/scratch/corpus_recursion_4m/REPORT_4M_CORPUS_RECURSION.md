# REPORT_4M_CORPUS_RECURSION

**LPI-117 · 4M-context corpus recursion run (pass 1) + budget-smart resume (pass 2)**
Model: `opencode/subq-savant-1.4-free` (4M context). Date: 2026-12-16.
Scope: own shots at brushed-past theorems, exact verification, and a ranked frontier menu for a
stronger prover wave. **Deeper wave NOT launched: PI greenlight still required.**

- Pass-1 transcript (recovered): `expedition/scratch/ext_opencode_4m_corpus_recursion.log`,
  1,469,008 B, 143 JSONL events, 43 completed steps, peak logged context 326,347 tokens,
  25,054 output tokens, 78,028 reasoning tokens. The run hit `rc=124` while finalizing the verifier.
- Corpus bundle used by the sweep: `expedition/scratch/SUBQ_4M_BUNDLE_DEC15.md`,
  1,309,539 B / 4,682 lines / 312 sections.
- Resume artifacts: `expedition/scratch/corpus_recursion_4m/verify_4m_recursion_unlocks.py`
  (exact verifier), `CORPUS_RECURSION_4M_CERT.json` (deterministic cert), this report and
  `FRONTIER_TARGETS_RANKED.json`.

**Verification:** `VERIFY_3X_I=PASS` (`-I -B`, `-I -O -B`, `-I -B -W error` byte-identical;
`checks=183 failures=0`), `CERT_SHA256=190b1f849f27b9fd718cfd8d685d9d31ed4c35704c7568a3cc843496dac47e1b`
(file) / `f1d62f9333d1e963b9bef5345fcc11883bf02dcd261880311c329f4171bcc4cc` (payload).
No bare `assert`s, no host paths, no pycache. SymPy parts run under
`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` with the local `aletheia-gpu` venv.

---

## Savant's Own Verified Shots (`N1` local / `PROVED` / `FALSIFIED`)

These are my own derivations, exact-checked in the verifier. `N1` = a local deduction with no
priority claim; `N0` = prior corpus result. I separate what I cracked from what stays open.

### Shot A · General disk lower bound beats the general atom bound (`PROVED`, `N1`)

**Setting.** Tao's ISP disk problem: `n` middle complex atoms `u_j`, `|u_j| <= eps`, with power
sums `sum u_j^a = -2` for even `a` and `0` for odd `a`, `1 <= a <= 2M` (`d = 2M+1`). With
`t = eps^2 = 1/r^2` the exact Toeplitz reduction is

    W* = 2 lambda_max(C),   C_ij = r^|i-j| (i != j),   C_ii = 0,

and the corpus's two-sided bounds are

    S + (M+1 - 2/(1-t)) t^M  <=  R_M = t^M W*/2  <=  S + (M+1 - 2/(1+t)) t^M,
    S = (1 - t^(2M+2))/(1 - t^2).

**My shot.** Expand the lower bound at `t = 1/4` exactly:

    L_M = (32/15)(4^M - 4^(-M)/16) + 2M - 10/3.

Compare with the general middle-atom bound `2^(2M+1)`:

    L_M - 2^(2M+1) = (2/15) 4^M + 2M - 10/3 - (2/15) 4^(-M) > 0   for every M >= 2.

Hence `n >= ceil(L_M) > 2^(2M+1)` for `M >= 2`, and the asymptotic ratio of the leading terms is
`16/15`. **Honest boundary:** at `M = 1`, `L_1 = 43/6 < 8 = 2^3`, so the improvement starts at
`M = 2` (the prior draft claimed all `M >= 1`; the exact verifier caught this).

**Stage A -> Stage B.** Stage A: strip the ISP labels (`d`, `eps`, list of atoms) to a log-radial
measure. Stage B: the Toeplitz Gram operator `C_ij = r^|i-j|`; the question becomes the largest
eigenvalue of a fixed tridiagonal Toeplitz matrix.

**Kill gate.** Exact LP/Toeplitz eigenvalue at `M = 3`, `t = 1/4` (already `183/183` exact here);
or an explicit 5-atom list at `eps = 1/2` beating the bracket.

### Shot B · Fiber concavity and the unqualified Prop. 7.2 failure (`PROVED`, `N1`)

**Setting.** Moran–Cordella quotient: sites `a_i`, charges `R_i`, barycentric `lambda` in the open
simplex, `J = sum lambda_i R_i`. Lemma 3.2 Eq. (3.4) of the dossier gives

    d^2 F(lambda)[v,v] = (1/J) w^T (2I - S^(-1)/d) w  -  Delta_fiber(v)/(d J).

**My shot.** On the affine kernel `K = {v : sum v_i = 0, sum v_i a_i = 0}` we have `w = 0`, so

    d^2 F[v,v] = -(1/(dJ)) sum_i (R_i/lambda_i) (v_i - lambda_i T)^2,   T = (sum v_i R_i)/J,

which is strictly negative for `v in K \ {0}`: `F` is strictly concave on every
positive-dimensional fiber. Exact checks on 5 rational cases.

**Counterexample to the unqualified equivalence.** Unit square, equal charges, `alpha = 1/2`,
`d = 3/2`, `lambda = (1/4,1/4,1/4,1/4)`, `v = (1,-1,1,-1) in K`:

    d^2 F[v,v] = -32/3 < 0    but    Hess V on T Pi = 2 alpha kappa (d-1) = 2 > 0.

So `p = 0` is a strict local minimum of `V` while `lambda` is a saddle of `F`: Prop. 7.2's exact
local-minimum equivalence genuinely needs affine independence (or the reduced quotient `F~`).

**Stage A -> Stage B.** Stage A: strip the charge labels to the multiplier measure `lambda` and the
fiber linear map `v -> sum v_i a_i`. Stage B: the Schur-complement Hessian `d^2 F` restricted to
`ker` of that map.

**Kill gate.** Any `N = 4` convex quadrilateral whose exact `Hess F~` has two negative eigenvalues
while `Hess V` is positive definite.

### Shot C · Q21 forcing bound beyond the on-disk sweep (`N1` local extension)

**Setting.** With the falling-binomial convention

    V(N) = sum_{j=0}^N C(N,j)(-4)^(N-j) C(2j,j) C(mN+sj,sj),
    Delta_r = V(n p^r) - V(n p^(r-1)),   Delta_0 = 0,

and, for inert `a = 0`, `F = (1 - a_p L + p^3 L^2) Delta`, `G = Q21 = (1 - a_p^2 L + p^5 L^2) F`.
Track 1A's why-peel used `v_p(Q21_r) >= 3r - 4` as an **input hypothesis** and logged the general
proof as `[OPEN]`.

**My shot.** Recompute `V` modulo `p^E` with an independent `p`-stripped hypergeometric ratio:
`p = 5, s = 3, m in {1,2}` to `r <= 9/8` and `p = 7, s = 4, m in {1,2}` to `r <= 7` give
`v_p(Q21_r) >= 3r - 4` with nonnegative excess. The `m = 0` centre tower is exactly
`v_p(Delta_r) = 3r` (`p = 5`, `r <= 8`; `p = 7`, `r <= 6`).

**Stage A -> Stage B.** Stage A: strip the source labels (`s`, `p`, `m`, `n`) to the recurrence.
Stage B: the Mahler-type operator `(1 - a_p^2 L + p^5 L^2)(1 - a_p L + p^3 L^2)` on the valuation
filtration.

**Kill gate.** Any `(p,s,m,n,r)` with `v_p(Q21_r) < 3r - 4` (one violation defeats the route to
unconditional sharpness).

### Shot D · Triangle caustic has no cusp (`PROVED` for the tested exact cases, `N1`)

**Setting.** For a triangle with sites `A_i`, `d = alpha + 1`, frame `S(lambda)` and
`H = 2dS - R_p I`, the caustic is `det H = 0`. A cusp of the charge-space image requires the
kernel direction of `H` to be tangent to the caustic, i.e. `adj(H) . grad(det H) = 0` (when `H = 0`
the whole adjugate vanishes, so this condition covers rank-0 points too).

**My shot.** For 3 rational triangles (`3-4-5`, `5-12-13`, `13-14-15`) and `alpha in {1/2, 1, 2}`:

    gcd(det H, adj(H) . grad(det H)) = 1   over Q    =>  0 cusps in the open simplex.

Also `S(I) = I/2` exactly at the incenter for every triangle, and `det H` changes sign on an exact
rational segment inside the simplex, so the caustic is non-empty. **Honest note:** an earlier
`R_p`-cleared cusp polynomial had spurious factors supported at the simplex vertices; the direct
adjugate condition is the correct test.

**Stage A -> Stage B.** Stage A: strip the triangle labels to barycentric weights. Stage B: the
Gauss map `lambda -> H(lambda)` and its rank-1 discriminant curve.

**Kill gate.** A rational triangle and rational `alpha > 0` with a common zero of `det H` and
`adj(H) . grad(det H)` inside the open simplex.

---

## Part 1 · Top 10 "Major Theorems We Touched and Brushed Past"

Ranked by significance x proximity, across failure modes (A) 90%-proved stop, (B) two halves in
different tracks, (C) disguised classical conjecture, (D) falsified claim hiding a deeper law,
(E) unpulled historical thread.

| # | Candidate | Mode | Proximity evidence | Major-theorem estimate |
|---|-----------|------|--------------------|------------------------|
| 1 | Exact integer atom count in the ISP disk | A | `554 <= D*_int(9,1/2) <= 558`, 555 open | `N2` (named problem) |
| 2 | Unconditional `v_p(Q21_r) >= 3r-4` | A/B | Track 1A peel used it as hypothesis | `N1`/`N2` |
| 3 | Caustic/cusp classification for all triangles and alpha | A/C | OQ5 of Moran–Cordella; Besevic only alpha=1/2 | `N2` |
| 4 | Corrected local-minimum equivalence via the reduced quotient | D | Prop. 7.2 stated "without nondegeneracy" | `N1` |
| 5 | Universal Riesz value `beta*(r) = 1/3` + anti-conformal incenter | B | `math0#134`, two proofs separated | `N1`/`N2` |
| 6 | Affine prime triple behind polycube excess 16 | C | `n = 24t-1`, 279 hits <= 10^6 | `N2` (Dickson specialization) |
| 7 | Exact `T(8)` for trifferent codes | A | `20 <= T(8) <= 21` | `N2` |
| 8 | Structural law behind Wilkinson sign-flip cliffs | D | `AC 0/22`, honest `FALSIFIED/PARTIAL` |
| 9 | Fermat-quotient carry wall beyond `p <= 199` | E | 75,791 pairs at 167 primes | `N2` |
| 10 | Rational count series for marble walks | E | `R_1,R_2,R_3 = 1,2,3` is `N0`; general `N,j` open | `N1` |

### 1. Exact integer atom count in the ISP disk (mode A) — highest priority

- **Verbatim evidence:** `554 <= D*_int(9,1/2) <= 558` and `551.797866353705 < W*(4,1/2) < 551.797866353706`
  (`expedition/scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`,
  `verify_sop27_isp_unlocks.py`, `SOP27_ISP_UNLOCKS_CERT.json 853213e2`;
  `Foundation-0/math0#135@235969e5`). Tao's primary source: `portal_2612_21477/src/main.tex`
  lines 873–905 and 1100–1249. `D*_int(2M+1,eps) >= 2M+4` is proved; `553`/`555` are not.
- **Stage A -> Stage B:** strip the ISP/block labels -> the scalar disk moment operator
  `C_ij = r^|i-j|`; the remaining question is an integer lattice-point count in a spectrahedron.
- **Why brushed past:** the wave shipped the *asymptotic* theorem (`2M+4`, `2r^M + O_M(r^(M-1))`)
  and the all-M certificate, then jumped to the next portal; the one missing integer at `d = 9`
  needs a finite signed-count classification, not a new idea.
- **Major theorem candidate:** `D*_int(2M+1, 1/2)` is exactly determined for every `M <= 4` by the
  four sign-character cuts; in particular `D*_int(9,1/2) = 555` or `554` with an explicit
  obstruction for the other.
- **10-minute kill gate:** exact rational LP at 555 with the four sign-character cuts; if any
  half-integral quadrant count passes, the candidate value moves.

### 2. Unconditional Q21 forcing (mode A/B)

- **Verbatim evidence:** `F = (1 - a_p L + p^3 L^2) Delta`, `G = Q21 = (1 - a_p^2 L + p^5 L^2) F`,
  `v_p(Q21_r) >= 3r - 4`; `[OPEN] Prove the unrestricted Q21 input and seed estimates independently,
  or find a violating family. One violation defeats that route to unconditional sharpness.`
  (`expedition/scratch/autopeel_queue3/SOP27_WHY_PEEL_TRACK1A_INERT_Q21.md`,
  `verify_inert_q21_probe.py`, `TRACK1A_INERT_Q21_CERT.json`; `math0#128` recurrence lemmas;
  `bala_full_lean/Bala/{Sequence,UniversalIff}.lean`). At `(3,5,1,1,1)` the quotient
  `(18464-4)/5 = 17 mod 25` has order zero, killing the universal SOP-25 strengthening.
- **Stage A -> Stage B:** strip source labels `(s,p,m,n)` -> the two-step valuation recurrence
  `b_r = floor(5r/2) - 2` with Newton-polygon slope `5/2`.
- **Why brushed past:** the on-disk sweep stopped at one prime range; the why-peel proved the
  conditional chain and moved on, although the exact recurrence code already existed.
- **Major theorem candidate:** for all primes `p >= 5`, all `s >= 3`, all `m >= 0`, `n >= 1`,
  `r >= 1`: `v_p(Q21_r) >= 3r - 4`, with equality attained infinitely often.
- **Kill gate:** exact modular recurrence at `(p,s,m,n,r) = (5,5,3,2,1)` and a 10-minute scan for
  a violating family; one witness is decisive.

### 3. Caustic/cusp classification for all triangles and alpha (mode A/C)

- **Verbatim evidence:** dossier line 178: *"Degenerate locus (caustic) for general triangles and
  `alpha > 0` ... extending Besevic [2]'s deltoid caustic analysis for Coulomb `alpha = 1/2`."*
  Besevic: Zenodo `25069237`, `hexagon:2612.01132v2` (`expedition/scratch/portal_2612_22234/FULL_PAPER_DOSSIER.md`).
- **Stage A -> Stage B:** strip triangle labels -> the Gauss map `lambda -> H = 2dS - R_p I`.
- **Why brushed past:** the corpus proved `S(I) = I/2` and the anti-conformal incenter theorem
  (`det DS_I = -1/r_in^2`, `3`-cusped deltoid as `alpha -> 0^+`) and then treated the finite-alpha
  classification as future work.
- **Major theorem candidate:** for every triangle and every `alpha > 0` the charge-space caustic
  is a smooth closed curve with exactly `3` cusps when counted in the image (deltoid for all
  `alpha`, not only `1/2`).
- **Kill gate:** exact rational triangle/alpha with a common zero of `det H` and
  `adj(H) . grad(det H)` in the open simplex; or a numeric image-cusp count different from 3.

### 4. Corrected local-minimum equivalence via the reduced quotient (mode D)

- **Verbatim evidence:** Prop. 7.2: *"`p_*` is a local minimum of `V_alpha|_Pi` iff `p_* = p_{lambda_*}`
  with `lambda_* = Lambda(p_*)` a local minimum of `F` on `Delta^o` ... This holds even without
  affine independence"* vs Lemma 3.2 Eq. (3.4) fiber deficit `Delta_fiber >= 0`
  (`portal_2612_22234/FULL_PAPER_DOSSIER.md`; `Foundation-0/math0#134`).
- **Stage A -> Stage B:** strip charge labels -> the fiber quotient `F~(p) = inf_{lambda: p_lambda = p} F(lambda)`.
- **Why brushed past:** the dossier noted the gap but the wave shipped the `N = 5` Krawczyk and
  the `4D` simplex results instead.
- **Major theorem candidate:** `Hess F~(p)` has exactly the inertia of `Hess V_alpha(p)|_Pi`, and
  `F~` preserves chord unimodality; the square is the minimal counterexample to the unqualified
  statement.
- **Kill gate:** exact `N = 4` convex quadrilateral with `Hess F~` indefinite while `Hess V` is PD.

### 5. Universal Riesz value and anti-conformal incenter (mode B)

- **Verbatim evidence:** `beta*(r) = 1/3` for all `r in (-1, 3/2)` via `(-1/3)`-convexity of
  `|M_r''|`; `M_2(5) >= 5 > N-1`; Fiber-Deficit `32.045 > 3.170`;
  `partial_p S_aniso(I) = 0`, `partial_pbar S_aniso(I) = -Omega/r_in`, `det DS_I = -1/r_in^2`;
  `alpha_crit > (D-2)/2`; `9t^3 - 6t^2 + 13t - 3 = 0` with flat origin index `+6`
  (`Foundation-0/math0#134@1c0c07f5`, `SOP27_RIESZ_UNLOCKS_CERT.json 32447083`).
- **Stage A -> Stage B:** strip the Riesz/charge labels -> the frame operator `S = sum lambda_i n_i n_i^T`
  and the family of concave power means `M_r`.
- **Why brushed past:** two independent proofs were found and separated, but the sharp constants
  under arbitrary edge perturbations were logged `[OPEN]`.
- **Major theorem candidate:** the sharp KMS/Riesz constant for arbitrary chord perturbation is
  `1/3` with equality spaces classified by the cyclic inverse.
- **Kill gate:** a chord power at `k >= 4` where the real KMS identification certifies positive
  square-power coercivity.

### 6. Affine prime triple behind polycube excess 16 (mode C)

- **Verbatim evidence:** for `n = 24t - 1` the exact factor classifier reduces to
  `(12t+1, 6t+1, 8t+1)` all prime; `279` hits through `10^6` vs Hardy–Littlewood
  `[314.783, 316.590]`; witnesses `t = 1..4: 9,25,25,49`; `t = 5: 61,31,41`. Source:
  `mgpai22/math` `missing-119` + `expedition/scratch/mgpai22_math_excavation_report.md`
  (`330d0053`), `autopeel_queue3` `mgpai22_upper_missing119` peel.
- **Stage A -> Stage B:** strip the polycube geometry label -> the admissible affine triple plus
  a local sieve (`nu = 0` at `2`, `1` at `3`, `3` for `ell >= 5`).
- **Why brushed past:** we treated it as a finite gap-closure (`m = 16` at `n = 119`) and shipped
  the geometric classifier; the arithmetic reformulation is a named open problem in disguise.
- **Major theorem candidate:** there are infinitely many `t` with all three forms prime (a
  specialization of Dickson's conjecture); the exact count satisfies a HL-type asymptotic.
- **Kill gate:** an unsound residue filter discarding `119`, or a new admissible branch at the same
  excess failing the `119` truth table.

### 7. Exact `T(8)` for trifferent codes (mode A)

- **Verbatim evidence:** `20 <= T(8) <= 21`; a `20`-word primal witness and exclusion of `22`
  leave one integer (`expedition/scratch/api_open_math_cascade_p3/REPORT_API_OPEN_MATH_PILOT3.md`,
  `PILOT3_EXACT_CERT.json 7b60e93d...`; the fourth-moment bound `43/18 + o(1)`).
- **Stage A -> Stage B:** strip the word-family labels -> the maximum-size trifferent code in `{0,1,2}^n`.
- **Why brushed past:** the general upper bound was proved and the exact small case deferred.
- **Major theorem candidate:** `T(8) = 20` (or `21`), with a structural classification of extremal
  codes for all `n <= 8`.
- **Kill gate:** an explicit `21`-word trifferent code at `n = 8` or an exact exclusion proof.

### 8. Structural law behind Wilkinson sign-flip cliffs (mode D)

- **Verbatim evidence:** `AC 0/22`; swing-equation false PD `160/159/211` of `456`;
  `0` incorrect decisive certificates; storage PD loss `5/240`; negative `dgesv` `106/2796`;
  subtracted `> 10%` in `1236/2705`; `kappa = 2^54`, `7.5791225147744018e-17` rad, repair
  `< 6.854e-16` (`expedition/scratch/vector4_wilkinson_cliffs/REPORT_VECTOR4_WILKINSON_CLIFFS.md`,
  `VECTOR4_WILKINSON_CERT.json f5708c93ce3cd9970830388ab39355e710828b2f7aec96869ea83e0f5b414ec9`,
  `Foundation-0/f0#95@75c4725c`).
- **Stage A -> Stage B:** strip the physical system label -> exact rational inertia (`LDL^T`) of
  the symmetric matrix; compare with a floating Cholesky certificate.
- **Why brushed past:** the honest verdict was `FALSIFIED/PARTIAL` "universal cliff"; nobody formulated
  the replacement law.
- **Major theorem candidate:** a sharp storage-boundary theorem: a floating certificate is decisive
  iff `kappa * eps < tau_retained`, and the repaired factor is exact below `6.854e-16`.
- **Kill gate:** one system with a decisive wrong certificate, or exact inertia differing from the
  repaired factor on any of the 22 systems.

### 9. Fermat-quotient carry wall beyond `p <= 199` (mode E)

- **Verbatim evidence:** `75,791` pairs at `167` odd primes, including each empty prefix; "the
  first height at seven differs from the generic minimum rule"; `23` exceptions at eight primes all
  have order two; no new order-three or order-four lift through `1,000`
  (`expedition/scratch/track1a_p3109_neighbors/`, `SOP27_WHY_PEEL_..._P3109`, the `p <= 199`
  carry wall; `bala_full_lean/Bala/Sequence.lean`).
- **Stage A -> Stage B:** strip the prime label -> the carried binomial valuation operator
  `v_p(C(pA, pB))` with the base `-4` classification.
- **Why brushed past:** the sweep was extended a few primes at a time and then parked for the Dec 15–16
  waves.
- **Major theorem candidate:** for every `p`, the first stable height is a closed-form piecewise
  polynomial in `p`, and order-`k` lifts for `k >= 3` are exactly classified by the carry basis.
- **Kill gate:** exact expansion at one new prime finding an order-3/4 lift outside the predicted set.

### 10. Rational count series for marble walks (mode E)

- **Verbatim evidence:** `R_1,R_2,R_3 = 1,2,3` is `N0`; general fixed `N,j` rationality uses finite
  spatial memory; `418` budgets compared to all vertices including long chords; `q = 19,20` packing
  boundary; retaining the constant proves `81/4000` under the same hypotheses
  (`expedition/scratch/portal_1337_wave2/`, `portal_freer_glazer` peel).
- **Stage A -> Stage B:** strip the walk labels -> the transfer operator on spatial offsets; the
  tilted-mass LP.
- **Why brushed past:** the finite batch was verified and the general generating function deferred.
- **Major theorem candidate:** the marble-walk count series is algebraic of bounded degree, with
  poles classified by the packing boundary.
- **Kill gate:** an exact transfer count at `N = 6, j = 2` where the proposed series coefficient fails.

---

## Part 2 · Cross-Corpus Grand Convergence Map (zero vocabulary smuggling)

Only operator families with a typed Stage A -> Stage B map and exact shared formulas are listed.
Everything else is an explicit negative control.

### F1 · Fiber-elimination / Schur-complement operator

Stage A: strip charge/agent labels. Stage B: `S = sum lambda_i n_i n_i^T`, `H = 2dS - R_p I`,
and the fiber quotient `F~ = inf_{lambda: p_lambda = p} F`.

> **Correction (2026-12-16, math0#149):** the fiber quotient must be $\widetilde F=\sup_{\lambda:p_\lambda=p}F$ (F is strictly concave on fibers); the inf is attained only on the fiber boundary. See `../frontier_fs04_reduced_quotient/`.


- `point-charges` Prop. 7.2 and Lemma 3.2 Eq. (3.4): `Delta_fiber` and `d^2F` (this report, Shot B).
- `Riesz simplex` (`math0#134`): the same `S`, with `Hess F~` restoring inertia.
- `PC-WSC` / `continuum` Thomson–Schur: `S = sum w_j u_j u_j^T` and the resistance Gram.
- **Negative control:** Track 1A Q21 does **not** join: it is a valuation recurrence on a lattice,
  with no positive-definite fiber to eliminate. `bio_connectome` has no verified bridge to F1.

### F2 · Toeplitz / moment-spectral operator

Stage A: strip the index labels. Stage B: the Toeplitz matrix with symbol `K`.

- ISP disk: `C_ij = r^|i-j|` (`i != j`), `W* = 2 lambda_max(C)` (Shot A).
- KMS quadrinomial / Schur–Cohn: `K(q)_ij = q^|i-j|`, `2(K(q)-I)`; cyclic inverse
  `S_ij = sin(theta|i-j|)` with sharp constant `1/3` (`math0#134/#135`).
- **Negative dot product:** the caustic Gauss map (F3 in Part 1) is a rational-map discriminant,
  not a Toeplitz symbol; the gcd computation is decisive where a spectrum is not.

### F3 · p-adic carry / valuation recurrence

Stage A: strip the source labels `(s,p,m,n)`. Stage B: the Mahler-type operator
`(1 - a_p^2 L + p^5 L^2)(1 - a_p L + p^3 L^2)` and its Newton polygon.

- Track 1A Q21 (`Shot C`), Fermat-quotient carry wall, Bala base `-4` classification,
  Morita `Gamma_p` depth-2 shadows.
- **Negative control:** the archimedean disk moment problem (F2) has no carries; importing
  `v_p` language there is meaningless.

### F4 · Exact rational inertia / sign-decision

Stage A: strip the physical labels. Stage B: exact `LDL^T` inertia, polynomial gcd, resultant.

- Wilkinson cliffs (Part 1 #8), caustic gcd (Shot D), Schur–Cohn odd wall, `Hess` determinants.
- **Negative control:** floating `dsyevd`/`dpotrf` is not a decision procedure; the 456-direction
  swing counts show why.

### F5 · Affine admissibility / CRT sieve

Stage A: strip the geometric label. Stage B: the affine forms plus a local sieve.

- Polycube excess `16` -> `(12t+1,6t+1,8t+1)` (Part 1 #6), odd-polygon cyclotomic values,
  incenter lattice denominators.
- **Negative control:** Hardy–Littlewood heuristics are evidence, never a theorem.

**Untested braids worth a wave:**

- `F1 x F4`: exact inertia of `Hess F~` on `N = 4` convex quadrilaterals (two local minima?).
- `F2 x F4`: KMS quadrinomial even case via Schur–Cohn pivots.
- `F3 x F5`: Fermat-quotient carry wall crossed with the affine sieve (both are carried binomials).
- `F2 x F3`: is there a p-adic Toeplitz symbol whose reduction at `p` is the Q21 recurrence?
  Not tested; currently only an analogy, so it is listed as open, not claimed.

---

## Part 3 · Prioritized Action Menu for PI Greenlight (DO NOT EXECUTE)

| Strike | Target Major Theorem | Unfair Corpus Edge | Recommended Model | First Kill-Gate Experiment | Tier / Risk |
|--------|----------------------|--------------------|-------------------|----------------------------|-------------|
| **FS-01** | Unconditional `v_p(Q21_r) >= 3r-4` for all `(p,s,m,n,r)` | Exact recurrence + Bala classification + 75,791-pair sweep already on disk | `gpt-6.3-astra` `ultra` | Exact modular recurrence at `(5,5,3,2,1)`; 10-min violating-family scan | `B3` / bound may be false for large `s` |
| **FS-02** | Exact `D*_int(9,1/2)` (554/555/556/557/558) | Toeplitz LP + signed-count machinery + all-M cert `853213e2` | `claude-opus-5-5` `xhigh` | Exact rational LP at 555 with four sign-character cuts | `B4` / continuous optimum not attained by integers |
| **FS-03** | Cusp/deltoid classification for all triangles and `alpha > 0` | Exact gcd over Q + incenter isotropy + 4D simplex companion | `gpt-6.3-astra` `xhigh` | Scan rational triangles/alpha for gcd > 0; compare alpha=1/2 with Besevic deltoid | `B3` / no lambda-space cusp but image folds remain |
| **FS-04** | Corrected Prop. 7.2 via `F~` and inertia match | `Delta_fiber` formula + square counterexample + Krawczyk | `claude-opus-5-5` `high` | Exact `N=4` convex quadrilateral inertia of `Hess F~` vs `Hess V` | `B3` / `F~` may fail `C^2` at collisions |
| **FS-05** | Infinitude of the affine prime triple `(12t+1,6t+1,8t+1)` | Exact classifier + 279 hits <= 10^6 + HL interval + CRT | `qwen4-max` | Extend exact count to 10^8 and compare HL; test one new admissible branch | `B4` / famous open conjecture |
| **FS-06** | Exact `T(8)` in `{20,21}` | 20-word witness + exclusion machinery at 22 | `qwen4-max` | SAT/ILP search for a 21-word trifferent code at n=8 | `B2` / search blowup |
| **FS-07** | Sharp storage-boundary theorem for sign-flip cliffs | 22 systems + exact rational inertia + 152/112-digit oracles | `claude-opus-5-5` `high` | One exact matrix where floating Cholesky says PD but exact inertia has a negative direction | `B2` / cliffs are system-specific |
| **FS-08** | Classification of Fermat-quotient order-3/4 lifts | 75,791 pairs at 167 primes + carry basis | `Anthropic API Batch Pilot 4` | Exact p-adic expansion for `p <= 1000`, find a new order-3/4 lift | `B3` / finite evidence, no density theorem |

**HOLD:** no deeper wave, external CLI, API call, `lake build`, push or PR is launched from this
report. `FRONTIER_TARGETS_RANKED.json` is the machine-readable twin of this table.

---

## Honest boundaries

- Shots A–D are `N1` local deductions (A and B in fact `PROVED` for their exact statements), with
  no priority claim. The caustic statement is proved only for the 12 tested (triangle, alpha) pairs.
- The Q21 sweep is finite; the general all-depth theorem remains open (FS-01).
- The disk integer count remains open at 555 (FS-02).
- No Lean was built in this pass (`LAKE_BUILDS=0`), and nothing was marked peeled.
