# SOP-27 Why-Peel · `lpi125_savant_cross` · Math × Physics Interposition

**Cluster:** `lpi125_savant_cross` (`EXP-PHYS-SAVANT-CROSS-1` + Wave-2 Strike C) · **Date:** 2026-12-16
**Trigger:** `LPI-108` auto-peel on `PROMOTE_TO_STAGE2` ×4 in `STAGE1_PROBE_VERDICTS.json`
**Method:** SOP-27 recursive why-peeling L0→L5 with a hard bedrock stop, LPI-95 five-lens neighbour excavation U-1..U-5. Every claim below is either recomputed by a named exact verifier or explicitly marked as a hypothesis with a kill gate.

<!-- SOP27-BEDROCK: STOP -->

---

## L0 · Observed convergence

### L0.1 Stage 1 (the strike matrix)

Fifteen exact-operator strikes were written own-terms-first as triples (ambient ring or cone `R`, operator `T`, caustic or boundary `C`), four per physics repo except gravity (three):

| Repo | Cards | Transfer types | Stage-1 probe | Exact checks |
|---|---|---|---|---:|
| continuum | C-1 Kron/Foster, C-2 Sherman–Morrison envelope, C-3 Hagedorn unit, C-4 Leech/Niven | 1 iso, 2 braid, 1 iso | `probe_continuum.py` (C-2) | 8,535 |
| gravity | G-1 AeST Schur inertia, G-3 scordatura `(1+z)^(-1/4)`, G-4 185 km/s wall | braid, iso, obstruction | `probe_gravity.py` (G-1) | 1,068 |
| fractals | F-1 Kerr golden boundary, F-2 Sabra `v_2 = −2n`, F-3 DSI null, F-4 Lindblad–Zeno Schur | braid, iso, iso, iso | `probe_fractals.py` (F-1) | 63 |
| physics0 | P-1 CHSH Faddeev–LeVerrier, P-2 Chandrasekhar moments, P-3 Ising self-dual, P-4 Darboux | braid, iso, braid, iso | `probe_physics0.py` (P-1) | 209 |

All four probes returned `PROMOTE_TO_STAGE2` with **9,875** exact-`Q` checks (1,068 + 63 + 8,535 + 209), zero falsified, zero partial, R4 parity across `-I -B`, `-I -O -B`, `-I -B -W error`. Grades at capture: two N2 calibration standards (F-3, F-4), five N1, eight N0.

### L0.2 Stage 2, Strike C (this wave)

`Foundation-0/continuum` PR **#83** (`feat/gain-realizability-hagedorn-tail`, head `964c1d8a6bc9a412b6e7e3f805a37fdc2ab88789`), `studies/gain-realizability-hagedorn-tail/`, **26,361** exact checks over `Z`, `Q`, `Q(√3)`, R4 parity byte-identical, `CERT.json` sha256 `138014a4…df960d`. It produced four results and two corrections to Stage 1:

1. **Passive region (rank one).** `|d| ≤ min(R₀, R_uw)` by the maximum principle and reciprocity, so `G ≤ min(ρ, 1/ρ)`, `G = 1` iff terminal edge, and `Gρ ∈ Q²`. Checked on all 401 repo instances.
2. **Triangle universality (rank one).** Every admissible `(G, ρ)` is produced by a 3-vertex triangle with closed-form rational conductances. The Wheatstone witness `27889/38773` is the triangle `(24, 36, 167)`. A four-cycle is needed only for a probed edge disjoint from the terminals.
3. **Bundle separation.** math0's defect `U − FY = det Gram(p−r, q−p)` (verified, ratio exactly 1) forces `FY = U` with one free vertex. At `(A,B,D) = (5,2,1)`, `t = 2`, four vertices realize `F = 62/23 ∈ (8/3, 14/5)`, while three are pinned to `14/5`.
4. **Hagedorn and the enclosure.** For Hagedorn, the reflection `z(y) + z(1/y) = 2` gives the factorization `(y+1)⁴(y² − 4y + 1)`, the exact prefix `−2479248084397/8 + (1610318867525/9)√3`, and conditional tail certificates. For the Frobenius enclosure, `B − ρI ≻ 0` is sharp, `Σ_{λ<0} λ² ≥ ρ²` is sharp, and abstention is forced in between.

**Correction A (to card C-2).** The card transferred math0's "four vertices suffice, three sometimes fail" onto the rank-one Sherman–Morrison envelope. That is wrong for rank one, where the interval has zero width (`AD = B²`, `FX = L`) and a triangle is universal. The 3-vs-4 separation is a **bundle** (rank ≥ 2) phenomenon only.

**Correction B (to card C-3 and issue #25).** The repo's interval `q_{4a}(y_H) ∈ (−0.74, −0.72)` is **not** certified by the degree-12 data. Explicit continuations `a₁₃ = ∓10⁶` exit on either side. It is certified under either of two stated hypotheses (decreasing ratios, margin ≈ 1.30×; `|a_n| ≤ C n⁵`, margin ≈ 1.96×). Law 3/Law 4 grading: **conditional N0**, not a closed wall.

---

## L1 · Why #1: why did all four repos yield exact certificates as soon as the domain words were stripped?

**Answer.** In each target the critical object is a sign or zero locus of a polynomial with integer coefficients in parameters that can be taken rational. The floating point in the source code was an implementation choice, not a property of the physics.

- **continuum.** By Kirchhoff's matrix-tree theorem, effective resistance is a ratio of spanning-tree polynomials with nonnegative integer coefficients in the conductances, so every response in C-1/C-2 is a rational function over `Z`. The Sherman–Morrison update is a Möbius map in the contrast (verified: 401 × 5 contrasts).
- **gravity.** The AeST Hessian minors `Δ₁ = 2rbd/B`, `Δ₂ = bT/(4B)`, `Δ₃ = bS/(16Br)` are rational in `(r, B, λ)`, so inertia is a sign pattern of rational functions.
- **fractals.** The Kerr horizon contains `√(1−χ²)`, but the Pythagorean parametrization `χ = 2k/(1+k²)` rationalizes it (the circle is a rational curve), after which the superradiance boundary is a cubic over `Q(k)`. The Sabra ripple is a rational geometric series with ratio `−1/2`.
- **physics0.** The CHSH Gram matrix is polynomial in `r` over a Pythagorean direction, and the Chandrasekhar moment law `(ϖ₀/2)α₀² − 2α₀ + 2 = 0` is a quadratic over `Q(ϖ₀)`.

The common structure is that each model is finite-dimensional, or truncated to be so, with structure constants that are rational: Kirchhoff incidence, Pauli algebra, conformal weights, shell ratio 2. A boundary defined by such equations is a semialgebraic set defined over `Q`. Exactness is therefore available by default, and floats only discard it. The negative controls confirm the mechanism is structural, not accidental. Signed conductance (min `R = −60/413`) leaves the passive region (19 instances), the PR box has no PSD completion, and doubled Kerr spin has no root on the branch. Change the structure and the certificate changes with it.

## L2 · Why #2: why do quadratic Pell/Chebyshev units sit on the critical boundaries of four unrelated theories?

**Answer.** Each boundary is the fixed locus of an **involution with small integer coefficients**. Fixed points of such involutions are roots of reciprocal or low-degree integer polynomials, and such roots are quadratic units in fields of small discriminant.

- **Hagedorn (`Q(√3)`).** Proved in Strike C: the free-field characters satisfy `z(y) + z(1/y) = 2`. Scalars and fermions are odd under `y ↦ 1/y`, and the vector letter alone carries the `+2`. The Hagedorn level `z = 1` is the fixed level of `z ↦ 2 − z`, so the Hagedorn polynomial is palindromic and monic, and its roots pair as `(y, 1/y)` with product 1. The quadratic factor `y² − 4y + 1` makes `y_H = 2 − √3 = tan(π/12)` a unit.
- **Ising (`Q(√2)`).** Kramers–Wannier `t ↦ (1−t)/(1+t)` has matrix `[[−1,1],[1,1]]` with `M² = 2I`. Its fixed point solves `t² + 2t − 1 = 0`, giving `t_c = √2 − 1 = tan(π/8)`, a unit.
- **Tsirelson (`Q(√2)`).** The Pell defects `8 − S² = 4/D_k²` at `D ∈ {5, 29, 169, 985}` come from the Pell convergents of `√2`. The rational Pythagorean directions approach the irrational optimum exactly as Pell solutions approach `√2`.
- **Kerr (`Q(√5)`).** At `(n,m,χ) = (1,1,1)`, `Ω_H = 1/2` and the boundary cubic factors exactly as `α³ − 2α + 1 = (α − 1)(α² + α − 1)`. The rational root `α = 1` lies outside the branch, leaving the golden unit `(√5 − 1)/2`.
- **Chandrasekhar (`Q(√3)`).** `a₁² = 4/3` is not itself a unit. Its `√3` is the two-point Gauss–Legendre node `1/√3`, a root of `P₂`, i.e. the root of a low-degree orthogonal polynomial. This is the same mechanism with a different involution, parity `μ ↦ −μ`.

Why *these* fields: discriminants 5, 8 and 12 are the three smallest real quadratic discriminants. An involution with entries in `{−1, 0, 1, 2}` cannot reach far, so its fixed points land in exactly these fields. **Selection caveat:** the 15 cards were chosen where exact structure was visible, so "dominate" holds within this sample and is not a census of physics.

## L3 · Why #3: why does one triple (R, T, C) govern both Archimedean signature flips and non-Archimedean valuation cascades?

**Answer.** Both are the same question, "what is the size of a polynomial value?", asked with two different absolute values on `Q`. The Schur operator `T` is compatible with every absolute value because the determinant is multiplicative.

- **Multiplicativity.** `det M = det A · det(M/A)` (Schur). An absolute value is multiplicative, so `|det M|_v = |det A|_v |det(M/A)|_v` for every place `v`. At the real place this is Sylvester additivity, `n(H) = n(H_ff) + n(S_P)`, as in G-1 and in the inertia pivots of Strike C. At a `p`-adic place it is additivity of valuations, `v_p(det M) = v_p(det A) + v_p(det(M/A))`.
- **Caustics are ties.** At the real place a sign flips where a determinant crosses 0, which is where leading contributions cancel. At a `p`-adic place, `v_p(Σ a_i x^i) = min_i (v_p a_i + i·v_p x)` unless the minimum is attained twice; the tie locus is the tropical hypersurface, and its Newton polygon is the Legendre–Fenchel (lower convex) hull of `{(i, v_p a_i)}`. The Archimedean analogue is the amoeba and its spine under Maslov dequantization `log|·|`, which converges to the same piecewise-linear max.
- **Sabra instance.** In `3k_nΣ_n = ε − δ(−1/2)^n` with `ε = δ`, the 2-adic valuation is fixed by the factor `2^n − (−1)^n`, which is odd. So `v_2(Σ_n) = −2n` with no tie, a cascade read off the Newton polygon. At the real place the same quantity has a fixed sign and size `≈ δ/(3·2^n)`, with a parity ripple of relative order `2^{−n}`. One expression, two places, two different readings of the same balance.

So `C` is always "where two terms balance". The real place sees balance as a zero crossing and the `p`-adic place sees it as a valuation tie, and `T` (elimination) transports both because it factors determinants.

## L4 · Why #4: retrodictive future-back inversion

Stand in a future where a physical claim is published as an exact certificate over a number field, a cone, or a valuation, checkable by a short program. From there these current defaults look archaic, and each has a concrete instance in this wave:

1. **Quoting a full coefficient from a truncated series without a tail certificate.** `q_{4a}(y_H) ∈ (−0.74, −0.72)` was asserted from a degree-12 prefix. The future form is a prefix in `Q(√3)`, a named growth hypothesis, and a critical constant (ratio ≤ 2.0896, `C ≤ 0.5596`).
2. **Bisection for algebraic boundaries.** `atom.js::alphaMax` bisects in floats a boundary whose minimal polynomial is known. The future form is the minimal polynomial plus an isolating interval.
3. **Two-code agreement as validation.** The Hagedorn source records two independent codes agreeing on `d₄(x_H) = −9.7` while both were wrong; only an exact dispersion identity exposed the missing `−4/3` counterterm. The future form is an identity check, not a vote.
4. **Tolerance-based sign decisions.** PR #67's guard pair decides PD-ness of an enclosure but never states what the data *cannot* decide. The future form is the three-region theorem, with forced abstention certified by witnesses of both signs.
5. **Numerical coincidence as mechanism.** The 185 km/s four-way agreement (G-4) cannot be certified from summary moments, because the rank envelope is pointwise sharp. The future form demands a non-moment observable.
6. **Single-contrast checks of a family law.** The resistance Gram study verified Sherman–Morrison at `Δc = 1/2`. The future form verifies the Möbius family and its invariants (cross-ratio, passive region) once.

## L5 · Why #5: bedrock stop

Each "why" above terminates in one of the following theorems. They are not explained further from inside mathematics or physics, and the peel stops here.

- **Tarski–Seidenberg.** The first-order theory of real closed fields admits quantifier elimination; semialgebraic sets are closed under projection, and every sign question posed over `Q` here is decidable. This is why exact certificates *exist* for L1. Whether they are *short* is a separate, complexity-theoretic matter, outside this peel.
- **Positive-real (Herglotz/Cauer–Brune) passivity.** A passive one-port's impedance is a positive-real function; for resistive networks this reduces to a positive semidefinite Laplacian and the discrete maximum principle. This is the reason the passive region `G ≤ min(ρ, 1/ρ)` exists at all, and the signed-conductance null shows what breaks without it.
- **Ostrowski's theorem.** Every nontrivial absolute value on `Q` is equivalent to `|·|_∞` or to some `|·|_p`. Hence Archimedean sign flips and `p`-adic valuation ties are the *only* two kinds of boundary a rational certificate can have, which closes L3.
- **Dirichlet's unit theorem.** In a real quadratic field the unit group has rank 1, so one fundamental unit generates everything (`2 + √3`, `1 + √2`, `(1 + √5)/2`). This closes L2: once a boundary is a quadratic unit, it is a power of one number.

No further layer is opened. **SECOND_ORDER_EMERGENCE: NONE.** The new content of Strike C (passive region, triangle universality, bundle separation, conditional tail, enclosure regions) is graded N0/N1 in PR #83 and is not re-promoted here.

---

## LPI-95 · Five-lens neighbour excavation (U-1..U-5)

Each unlock names its lens, the repos involved, the exact Stage-1 test, and the kill gate. None has been run yet.

### U-1 · Same-reflection lens (continuum ↔ physics0): palindromic Hagedorn polynomials beyond N = 4
- **Claim to test.** For a free-field content whose letters satisfy `z(y) + z(1/y) = c`, the Hagedorn level is reflection-fixed iff `c = 2`. In that case the Hagedorn polynomial is palindromic and, when monic over `Z`, every root is an algebraic unit.
- **Stage-1 test.** Enumerate the contents (n_s scalars, n_v vectors, n_f Weyl fermions) with n ≤ 6 each. Compute `c` and the Hagedorn polynomial exactly, factor over `Z`, and record the norms of the roots in (0, 1).
- **Kill gate.** Any content with `c = 2` whose root in (0, 1) has norm ≠ ±1, or any `c ≠ 2` content with a palindromic Hagedorn polynomial.

### U-2 · Same-boundary lens (fractals): is the golden Kerr point isolated?
- **Claim to test.** At extremal spin (`Ω_H = 1/2`) the boundary cubic is `α³ − 2n²α + n²m = 0`. A rational root `α = 1` requires `m = 2 − 1/n²`, so `(n, m) = (1, 1)` is the **only** case where the cubic splits off a rational root and leaves a quadratic unit. The golden point would then be isolated, not the first of a family.
- **Stage-1 test.** Exact rational-root and discriminant census for `1 ≤ n ≤ 30`, `1 ≤ m ≤ n`, plus the splitting field of each cubic.
- **Kill gate.** Any other `(n, m)` with a rational root, or a family of quadratic-unit boundaries along a rational spin curve `χ(k)`.

### U-3 · Valuation lens (physics0 ↔ gravity ↔ fractals): `p`-adic ladders at Archimedean cliffs
- **Claim to test.** Sabra's `v_2(Σ_n) = −2n` has analogues at the other boundaries: `v_2`/`v_5` of the Tsirelson defects `4/D_k²` along the Pell sequence, and `v_p(Δ₃)` along the AeST binding cliff `(B, λ) = (1, 1)`.
- **Stage-1 test.** Exact valuations for `k ≤ 40` Pell steps and for 200 rational points approaching `r_binding = 8`; fit the Newton polygon.
- **Kill gate.** No affine valuation ladder (slope not constant over ≥ 10 consecutive steps), in which case L3's "one triple, two places" is decorative for these cards.

### U-4 · Obstruction lens (point-charges, incentre-lattices): enclosure decisions on existing certificates
- **Claim to test.** The three-region theorem of PR #83 recovers decisions that the `B ± ρI` guards abstain on whenever a stored Hessian has two or more negative eigenvalues. Candidates are the Krawczyk/Bareiss certificates behind `point-charges#26` (Maxwell `n = 8: 51 > 49`) and the Voronoi-optimality Gram checks in `incentre-lattices`.
- **Stage-1 test.** Extract every stored `(B, ρ)` pair, compute exact inertia by Schur pivots, and apply `Σ_{λ<0} λ² ≥ ρ²` where eigenvalues are rational or isolable.
- **Kill gate.** Zero cases with `n_−(B) ≥ 2` in the abstention region, which would make the theorem correct but useless for these repos.

### U-5 · Historical lens (bayt-al-hikma, SOP-16): half-angle tangents and Pell units in the chord tradition
- **Claim to test.** The critical points `t_c = √2 − 1 = tan(π/8)` (Ising) and `y_H = 2 − √3 = tan(π/12)` (Hagedorn) are half-angle tangents of `π/4` and `π/6`, produced by `t ↦ t/(1 + √(1 + t²))`. The same values enter classical chord and shadow tables through the half-chord and shadow (tangent) relations.
- **Stage-1 test.** First, verify in exact `Q(√2)` / `Q(√3)` that the half-angle map sends `1 ↦ √2 − 1` and `1/√3 ↦ 2 − √3`. Then check whether the al-Battani chord identities in `bayt-al-hikma` reproduce these entries exactly, not as sexagesimal approximations.
- **Kill gate.** If the repo's identities only reach these values approximately, the link is historical colour and not an exact operator transfer, and it is recorded as such.

---

## Ledger

| Item | Value |
|---|---|
| Stage-1 exact checks | 9,875 (4/4 `PROMOTE_TO_STAGE2`) |
| Strike C exact checks | 26,361 (PR #83, R4 parity PASS) |
| Corrections issued | 2 (C-2 rank-one transfer; C-3/#25 tail interval conditional) |
| Bedrock theorems | Tarski–Seidenberg, positive-real passivity, Ostrowski, Dirichlet units |
| Second-order emergence | none (stop at bedrock) |
| Unlocks | U-1..U-5, each with an exact Stage-1 test and kill gate |
