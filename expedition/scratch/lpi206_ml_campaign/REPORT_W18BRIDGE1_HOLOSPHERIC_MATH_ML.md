# REPORT W18-BRIDGE1 — Holospheric Recursion × SOP-27 Why-Peel: Math Corpus × Mechanistic Interpretability × Drop-In Inference Optimization

**Date:** 2026-12-20 · **Model:** `opencode/subq-savant-1.4-free` (4M context) · **Status:** `COMPLETE`
**Method:** Law-5 `Stage A → Stage B → 1-Unchanged-Check`; `SOP-27` `T1–T4` False-Bedrock Sieve; `SOP-22b` Braiding.
**Exact verifier:** `scripts/verify_w18bridge1_operators.py` (`345` checks, `3× R4` byte-identical, `SHA-256 3cb2ccc666914bcf7f913cce2a36f2c7899ec03b99bc94117be701ad677cf5e9`; stdout `615b31aa9602…6568b9`).

---

## 0. Inputs actually read, and the interposition receipts

Read directly (no summary-of-summary): `interp_headline_paper/paper.md` (full 344-line paper), `SOP27_WHY_PEEL_W18A5C_COMPLETE.md` (275 lines, all tables), `cartography/crystals/coordinator_crystal.md`, `cartography/PI_IDEAS_LEDGER.md` (recent math: `LPI-152` Strassen+Cantor meta-bedrock, `LPI-144/148/151` ABC, `LPI-165/166/167` DAZE, `LPI-189` anti-holospheric inverse/cancellation, `LPI-21` hone Woodbury), `scratch/math_to_math_convergence_weave/BRAID_MATRIX.md`, `scratch/lpi186_holospheric_recursion/REPORT_HOLOSPHERIC_RECURSION_DEC20.md`, `scratch/lpi189_anti_holosphere/SPEC_lpi189_anti_holosphere.md`, `EXPLORATORY_WRITEUP_ML_BREAKTHROUGHS_V16.md` (Gate-switch vs Value-brake, negative attention–MLP opposition), `SOP27_WHY_PEEL_W8A_MINIMAL_FINGERPRINTS.md`, `repro_w18_lxe2_q4x_cholesky.py`.

Interposition (read-only, exact-operator pillar matrix):
- `portal_ingest_interpose.py` on the RMSNorm/Fisher/Woodbury braid → **2/7 pillars**, exact-operator hits `recurrent_loop_state_transport(woodbury)` and `spectral_inertia_duality(inertia, schur complement)`.
- `portal_ingest_interpose.py` on the bit-allocation/Strassen/DAZE braid → **3/7 pillars**, hits `recurrent_loop_state_transport(recurrence)`, `matrix_sort_hardware_crossover(strassen)`, `spectral_inertia_duality(inertia, schur complement)`.
- `caelis_interpose.py` **could not start in this environment** (`ModuleNotFoundError: No module named 'transformers'`). Environment dependency gap, logged, not a mathematical failure; the geometric exact path is covered by the verifier instead.

---

## 1. Bridge ledger

| # | Bridge (Side A = math corpus, Side B = ML/interp/quant) | Stage B verdict |
|:--:|---|---|
| **B1** | Tikhonov/Sherman–Morrison resolvent `(H+aI)^{-1}` × RMSNorm radial-quotient Jacobian `J_x` | **PASS** (exact identity; sphere only at `ε=0`) |
| **B2** | `Caelis` `S^{d-1}` normalized simplex / Fisher–Rao de-squaring × softmax Fisher `F_p` | **PASS** (exact congruence; Hellinger isometry ×4) |
| **B3** | KKT water-filling / minimax-LP dual × `2^{-2b}` bit allocation (Prop. 1) | **PASS** (exchange theorem predicts all measured orderings) |
| **B4** | Schur / Kronecker inertia × block-separable down-projection risk (Prop. 2) | **PASS on the identity; OBSTRUCTED on separability** |
| **B5** | Affine half-line intersection / interval factorization × winner-interval theorem | **PASS** (with third-token preemption obstruction) |
| **B6** | Strassen preorder duality / Farkas × Schur–Woodbury conditioning (Q2) | **PASS locally; global Riemannian transfer OBSTRUCTED** |
| **B7** | Discriminant/square completion / rate–distortion × `L27 W_down` clipping (Q1) | **OBSTRUCTED as a complete explanation** |

**Count: `5 PASS / 2 OBSTRUCTED`.** Every PASS has an exact rational witness in the verifier; every OBSTRUCTED has an explicit obstruction certificate below. No lexical collision was promoted.

---

## 2. Detailed bridges

### B1 — PASS: the RMSNorm readout Jacobian **is** a Tikhonov/Sherman–Morrison resolvent, and the sphere is its `ε→0` limit

**Stage A (bare).** On `R^d`, `ε > 0`, `ρ(x) = (ε + ||x||²/d)^{1/2}`, radial quotient `R(x) = x/ρ(x)`. The two pure operators are: (i) Woodbury/Tikhonov `(H + aI)^{-1} = a^{-1}(I + H/a)^{-1} = λ(I + λS)^{-1}` (`λ = 1/a`, `S = H`), the exact 3-way identity that is already shipped in `LPI-60e`/`continuum#59` and used by `PC-WSC` `H_a = H + aI`; (ii) Sherman–Morrison `(I + uv^T)^{-1} = I − uv^T/(1 + v^Tu)`.

**Stage B (exact operator).** With `J_x = dR(x) = ρ^{-1}I − xx^T/(dρ³)` (paper Prop. 2), Sherman–Morrison at `u = v = x/√(dε)` gives

```
J_x = ρ^{-1} (I + x x^T/(d ε))^{-1}          [exact, all x, all ε>0]
    = ρ^{-1} (I − u u^T/d),  u = x/ρ        [congruence form]
```

Spectrum exactly `{1/ρ (multiplicity d−1), ε/ρ³ (multiplicity 1)}` along `u`; `det J_x = ε/ρ^{d+2}`. At `ε = 0`, `J_x = ||x||^{-1}(I − xx^T/||x||²)` is an exact orthogonal projector onto `x^⊥` (kernel `span{x}`).

**1-Unchanged-Check (B1, 21 checks).** Sherman–Morrison product `= I`; `(I − xx^T/(dρ²))x = (ε/ρ²)x`; `(I − xx^T/(dρ²))² = (I − xx^T/(dρ²)) − (ε/(dρ²·ρ²))xx^T`; `det(I − xx^T/(dρ²)) = ε/ρ²`; `ε=0` idempotence and exact kernel; Tikhonov 3-way identity on an exact `3×3` rational `H`, `a = 2/7`.

**Interpretation.** This is the cleanest bridge of the run: the "holospheric radial projection `Π_{S^{d-1}}`" that motivates Q1 is *exactly* a rank-one resolvent, and the spherical projection is the `ε = 0` idealization. For the real Qwen final RMSNorm (`ε = 1e-6`) the radial direction is **not** annihilated: its relative sensitivity is `ε/ρ²`, i.e. `~10^{-6}` of the tangential one. That is the quantitative form of "radial errors are almost free" and it is the operator behind the Value-brake / logit-norm-shrinkage diagnostics: shrinking `||h||` is a radial move whose first-order effect on the readout is suppressed by `ε/ρ²`.

### B2 — PASS: softmax Fisher geometry is exactly a congruence of the holospheric projector, and the Hellinger sphere does **not** cancel

**Stage A (bare).** `p ∈ Δ^{V−1}`, `F_p = diag(p) − pp^T`; `u = √p ∈ S^{V−1}`; `P_{u^⊥} = I − uu^T`.

**Stage B (exact operator).** 

```
F_p = diag(u) (I − u u^T) diag(u)      [exact congruence, u = √p]
In(F_p) = In(I − uu^T) = (V−1, 0, 1)   [Sylvester]
F_p 1 = 0;  F_p diag(1/p) v = v for 1^T v = 0
4 Σ (du_i)² = Σ (dp_i)²/p_i            [Hellinger isometry, p = u², u·du = 0]
```

**1-Unchanged-Check (B2, 43 checks).** `F1 = 0`; `δ^T F δ = Σ p_i(δ_i − p·δ)² ≥ 0`; the congruence; the inertia `(V−1,0,1)` (witnessed at `V=4`); the tangent-space inverse identity; the Hellinger factor-4 identity on rational sphere points.

**Holospheric cancellation/reverse test.** The inverse of `p ↦ √p` is `x ↦ x²` (de-squaring). Applying it does **not** remove the spherical metric: it maps the radius-2 sphere isometrically onto the Fisher simplex with metric factor exactly 4. Hence the sphere here is an *isometric embedding*, not an information-geometric imprint, and the Fisher simplex has constant curvature `1/4` (= `1/R²` for `R = 2`). Irreducible residue after cancellation: the factor `4` and the quadratic variance `F_p` itself. This is the exact opposite verdict to B1, where the sphere cancelled (up to `ε`).

### B3 — PASS: `2^{-2b}` bit allocation is a KKT water-filling problem and its 4:1 exchange criterion predicts **every** measured Gate/Value ordering

**Stage A (bare).** `min Σ_i S_i 2^{-2b_i}` s.t. `Σ b_i = B`, `b_i ∈ Z`. `b ↦ 2^{-2b}` strictly convex (second difference `9/16·2^{-2b}`); KKT dual variables equalize `S_i 2^{-2b_i} ln 2`; pairwise exchange `(b,b) → (b+1,b−1)` changes the loss by `(3/4)2^{-2b}(4S_2 − S_1)`.

**Stage B (exact operator).** This is exactly the separable-convex-resource-allocation operator whose dual is a finite LP with shadow prices `μ_i = S_i 2^{-2b_i} ln 2`; the exchange test is the simplex reduced-cost test, and Strassen's `rel_of_forall_lt` (`a ≤ b ⟺ ∀` monotone additive `ℓ`, `ℓ(a) ≤ ℓ(b)`) is the cone-separation form of the same duality. Proposition 1's `17/8` is the equal-sensitivity ratio `(1/4 + 4)/2`.

**1-Unchanged-Check (B3, 88 checks).** `17/8` exact; for 5 exact sensitivity pairs × budgets `2..8`, the global integer optimum is exactly the exchange-stable set (both directions); strict convexity; **measured-sensitivity prediction**: from 2-bit isolated KL, `S_G < S_V < 4S_G` on **both** checkpoints, which predicts `G3_V3 < G2_V4 < G4_V2`; the measured prose KL is `0.045284 < 0.174501 < 0.233961` (B) and `0.047536 < 0.141395 < 0.209909` (I) — all six predictions correct. Exact ratios `0.617648/0.126903 ∈ (4.86,4.88)` and `0.636181/0.125357 ∈ (5.07,5.08)`.

**Honest scope.** That the two observed KL reductions exceed the barrier constant `4` is a numerical coincidence, not a derivable threshold: the barrier compares two allocations under one loss, not two quantizers.

### B4 — PASS on the exact identity, OBSTRUCTED on block separability

**Stage A (bare).** For `G ⪰ 0` (`m×m`) and `Σ ⪰ 0` (`n×n`), the bilinear risk form `tr(ΔW^T G ΔW Σ)`.

**Stage B (exact operator or obstruction).** Exact Kronecker identity

```
tr(ΔW^T G ΔW Σ) = vec(ΔW)^T (Σ ⊗ G) vec(ΔW)
E ||A ΔW a||² = tr(ΔW^T A^T A ΔW Σ_a)      [Σ_a = E aa^T]
E[e^T M e] = tr(M Cov e) + (Ee)^T M (Ee)    [exact bias–variance]
```

The implemented per-block objectives are the **diagonal** specialization `Σ_a → diag(A_i)`. This is exact iff `Σ_a` is diagonal. **Obstruction certificate:** `ΔW_1 = [[-2,-2],[-2,-2],[-2,-1]]` has proxy `232`, full form `400`; `ΔW_2 = [[-2,-2],[-2,-2],[1,-2]]` has proxy `288`, full form `376`. The proxy ranks `ΔW_1 < ΔW_2` while the true risk ranks `ΔW_1 > ΔW_2` — a strict ranking reversal, so the separability assumption is not merely lossy but order-changing.

**1-Unchanged-Check (B4, 6 checks).** Identity; ensemble expectation; empirical second moment; proxy ≠ full; ranking reversal; bias–variance.

### B5 — PASS: winner sets are exact intervals under a fixed readout

**Stage A (bare).** `h(t) = h_0 + tu`, `z_i(t) = E_iΓh(t)/ρ(t)`, `ρ(t)² = q + 2ct + kt² ≥ ε`.

**Stage B (exact operator).** `sign(z_i − z_j) = sign(a_ij + b_ij t)` with `(a,b) = (E_i−E_j)Γ[h_0 u]`. Each comparison is a half-line; the winner set is an intersection of half-lines with `[0,1]`, hence an interval (paper Theorem 1, re-derived here as a bare object).

**1-Unchanged-Check (B5, 150 checks).** On `V = 5`, `121` exact grid points: denominator `≥ ε`; winner runs are contiguous (`{0: 0..77, 4: 78..120}`); every sign-reversing pair has an exact crossing `t* = −a/b ∈ (0,1)` with `a + bt* = 0` exactly (here `t* = 9/14` for the winning pair and `1/7` for a masked pair); for three exact interpolation directions, every token's winner set is an interval and a token winning at both endpoints wins at every interior point (at least one non-vacuous instance).

**Obstruction.** Pairwise analysis is not sufficient: token 3 crosses token 4 at `t = 1/7` yet never wins. Exact witness: `E_0 = (3,0,0)`, `E_1 = (2,1,0)`, `E_2 = (5,10,0)`, `h_0 = (1,0,0)`, `u = (−2,1,0)`: the pair 0/1 reverses (`3 > 2` at `t=0`; `−3 < −1` at `t=1`) while token 2 stays above both (`5` at both ends). Any count bound must carry the priority order; the endpoint corollary `A ∩ B' ⊆ W(t) ⊆ A ∪ B' ∪ C_*` is the correct statement.

### B6 — PASS locally: Schur complement = Farkas certificate = Strassen separation; the global Riemannian transfer is OBSTRUCTED

**Stage A (bare).** Preordered cone `C` with dual `C*`; Strassen separation `a ≤_C b ⟺ ∀ℓ ∈ C*, ℓ(a) ≤ ℓ(b)` (`rel_of_forall_lt`). Symmetric case: `M = [[A,b],[b^T,d]]`.

**Stage B (exact operator).** Exact square completion

```
v^T M v = (x + A^{-1}b y)^T A (x + A^{-1}b y) + S y²,   S = d − b^T A^{-1} b
min_x x^T A x + 2b^T x + d = S                     [Farkas dual certificate]
M ⪰ 0 ⟺ A ⪰ 0 and S ⪰ 0,   In(M) = In(A) + In(S)   [inertia additivity]
In(S^T M S) = In(M)                                  [Sylvester, S invertible]
```

**1-Unchanged-Check (B6, 14 checks).** Square completion on exact rational `v`; minimax value `= S`; PSD-cone separation on `b ∈ {1/2, 3/2, −2}` (separator `v` exists exactly when `M` leaves the cone); inertia additivity on 3 matrices; Sylvester congruence.

**Q2 verdict.** The genuine bare-operator unification is: *closed convex cone + supporting functional + Schur/Farkas dual certificate*. It is non-cancellable (inertia is congruence-invariant; the certificate is an exact identity). What does **not** transfer: Strassen's theorem lives on preordered semirings and the asymptotic spectrum of tensors (discrete algebra), whereas Fisher geometry is a smooth Riemannian metric. The shared object is the local quadratic form, not the global geometry or curvature.

### B7 — OBSTRUCTED as a complete explanation: exact MSE clipping is real but is not the KL objective

**Stage A (bare).** Per-block affine quantizer `Q_{b,α}` with step `2αr/(2^b−1)`, saturation `(|w−c|−αr)_+`; downstream loss `KL = ½e^T J^T A^T F_p A J e + O(e³)`.

**Stage B (exact operator or obstruction).**
- Exact: `70 × 128 = 8960 = d_model` columns, `1536 × 8960 = 13,762,560` down-proj weights.
- Exact: the MSE-optimal `α` is **strictly interior** on a heavy-tailed block (`α* = 3/4`, `MSE = 985/21168`; `α=1` gives `731/10584`, ratio `1462/985`; `α=0.35` gives `1237/10800`), while for an equal-magnitude two-point block `α = 1` is exactly optimal (`0` error vs `169/1600` at `0.35`). The optimum's location is a function of the tail fraction — there is no universal clipping law.
- Obstruction: the per-block selection minimizes `tr(B^T G B diag(A))`, which by B4 is the wrong objective whenever `Σ_a` is non-diagonal, and the downstream metric `J^T A^T F_p A J` couples blocks through `F_p` (vocabulary-wide softmax). The `4.87×/5.07×` numbers are *measured*, not predicted.

---

## 3. SOP-27 recursive Why-Peel with the `T1–T4` False-Bedrock Sieve

### Q1 — Why does extended `L27 W_down` clipping `0.35–1.00` slash 2-bit KL `4.87×/5.07×` **and** reverse the 3-bit below-FP32 PPL / logit-norm-shrinkage effect?

| Sieve | Substantive test and result |
|---|---|
| **T1** prototype / grid-wall / tooling split | **CONFIRMED artifact, PEELED.** The legacy 2-bit grid pinned `70/70` blocks at `0.65` for FROB/RAW/GAIN, so the legacy "metric equivalence" and much of the 2L gain were a grid wall. On the `2X` grid all pairwise selections separate (`15–54` blocks) and only one block (I-ACT) touches the floor. The 2X effect is not a grid artifact; the legacy one partly was. |
| **T2** basis / metric swap | **REAL and consequential.** FROB / RAW-E-Gram / GAIN-EΓ-Gram / ACT-EΓ-cal are four different `(G, Σ_a)` specializations of one Kronecker form. The best-KL metric is FROB on B and RAW on I; ACT is best for arithmetic but not for prose KL. "The optimal clipping" is metric-relative. |
| **T3** dual / quotient / inversion flip | **Two inversions, neither the same effect reversed.** (i) PPL/KL: at 3-bit, `ΔNLL = −0.032437` (B) / `−0.024473` (I) while `KL = 0.050017 / 0.046937`; at 2X, `ΔNLL = +0.075114 / +0.066587`. The exact identity `−log q_y + log p_y = KL(p‖q) + p^Tδ − δ_y` shows this is the sample-label-vs-teacher-expectation gap, not evidence that more shrinkage helps. (ii) The intervention-derived schedule is beaten by its inverse `INV` (earlier peel). |
| **T4** bedrock certificate vs `FALSE_BEDROCK_SUSPECT` | **Certified:** the resolvent identity, Fisher congruence, Kronecker trace, bias–variance, norm-shift sign indefiniteness (`+4` and `−12` exact witnesses), and exact per-block MSE optimum. **`FALSE_BEDROCK_SUSPECT`:** "per-block MSE minimization explains the KL drop". **Open boundary:** a full-`Σ_a` Fisher-weighted block objective measured end-to-end. |

**Peel to bedrock (L1→L5).**
- L1: KL between softmax outputs is a local quadratic form with Hessian `J_x^T A^T F_p A J_x`.
- L2: `J_x` is a rank-one resolvent `ρ^{-1}(I + xx^T/(dε))^{-1}` with a near-kernel radial direction (`ε/ρ²` relative sensitivity) and a `V−1`-dimensional Fisher metric on the logit numerator.
- L3: the error entering that form is `ΔW a` with `a` a heavy-tailed SwiGLU product `gate ⊙ up`; the risk is `tr(ΔW^T G ΔW Σ_a)` with non-diagonal `Σ_a`.
- L4: the per-block selector optimizes the diagonal proxy of that risk, so it is optimal for a different functional; clipping trades in-range step variance (`∝ α²`) against saturation bias.
- L5 (bedrock): matrix-inverse identity (B1/B4) + Shannon rate–distortion (bit budget) + Landauer (irreversible rounding). No further buildable "why" remains.

### Q2 — Why do Strassen duality / minimax-LP / Schur–Woodbury conditioning appear in **both** ABC/number theory and quant/interp? Genuine unification or imprint?

| Sieve | Substantive test and result |
|---|---|
| **T1** prototype / tooling split | **Partly tooling.** The interposition tools tag `Cayley/HoloSphere/lattice-sphere` hubs; that is retrieval vocabulary, not mathematics. The bare exact operators survive without the tags: `woodbury`, `schur/inertia`, `strassen` were hit as operators, and the `M2M` matrix carries explicit `⧇` walls beside the `⧅` braids. |
| **T2** basis / metric swap | **Invariant core identified.** Inertia is congruence-invariant (`In(S^TMS) = In(M)`, verified), so Schur-inertia is coordinate-free and cannot be a representational artifact. Fisher is coordinate-covariant: `F_p` in logit coordinates, `pinv(diag(1/p))` on `1^⊥`, and `4×` the Hellinger sphere metric. The sphere is a representation of Fisher, not an invariant of it. |
| **T3** dual / quotient / inversion flip | **Explicit inverse applied (Request #50 test).** (i) Cayley inverse `U ↦ (I−U)(I+U)^{-1}` blows up exactly at the antipodal pole `det(I+U)=0` (`LPI-189`); (ii) Fisher de-squaring `√p ↦ p`; (iii) RMSNorm de-normalization `h/ρ ↦ h`. After inversion: **survives** `F_p`, the Schur/Farkas certificate, the exchange criterion, and the `ε`-shift; **cancels** the unit sphere in the RMSNorm case (exact only at `ε = 0`); **does not cancel** in the Hellinger case (isometry with factor 4, curvature exactly `1/4`). |
| **T4** bedrock certificate vs `FALSE_BEDROCK_SUSPECT` | **Bedrock:** Sylvester inertia, cone bipolarity, the Tikhonov 3-way identity, `F = diag(u)P_{u^⊥}diag(u)`. **`FALSE_BEDROCK_SUSPECT`:** the universal claim "all our math converges to holospheric geometry" — de-normalization removes the sphere in the RMSNorm case (exactly at `ε=0`) and leaves an antipodal pole for Cayley, while Hellinger keeps it isometrically. **Open boundary:** any global Riemannian statement (curvature, geodesic convexity) transferring between the discrete preorder world and the Fisher world. |

**Gestalt fold.** `Q1` attractor: one quadratic form `q = g + Δ` on a finite lattice with a Gram budget and a discriminant defect (the Dec-20 Holospheric Recursion artwork). `Q2` erasure boundary: `ε` (RMSNorm shift), the grid floor `α_min`, the tangent-space `1^⊥`. `Q3` dual pistons: *bit budget* (rate–distortion) and *Fisher anisotropy* (which error directions are expensive) collide on the same exchange inequality `S_1 > 4S_2`.

---

## 4. Preregisterable Stage-1 strikes

### Strike 1 (`Moissanite-Labs/quant`) — Full-`Σ_a` Fisher-weighted block clipping at 2-bit `L27 W_down`
- **Hypothesis:** replacing the diagonal ACT proxy by the full Kronecker form lowers held-out prose KL at 2-bit by `≥ 8%` vs extended-grid FROB and `≥ 5%` vs diagonal ACT at the same 70-block budget.
- **Equation:** `α*_j = argmin_α tr(B_j(α)^T G_{EΓ} B_j(α) Σ_{a,j})`, `Σ_{a,j} = E[a_j a_j^T] ∈ Q^{128×128}`, grid `0.35..1.00` step `0.05`.
- **Baseline / intervention:** FROB 2X (`KL 0.126903 B`, `0.139366 I`) vs full-`Σ_a` ACT (same grid, same block budget).
- **Matched null:** `Σ_a` blocks permuted across blocks (diagonal preserved).
- **Kill gate:** KL reduction `< 3%` on both checkpoints, or the permuted null matches the intervention.

### Strike 2 (`Moissanite-Labs/interp`) — Radial errors are `ε/ρ²`-cheap: the near-kernel test
- **Hypothesis:** at matched Frobenius norm the KL from a down-proj error along `span{x}` is at least `10×` smaller than from a tangential error.
- **Equation:** `Δ = c·(x/||x||)y^T` vs `Δ = c·(v/||v||)y^T`, `v ⊥ x`; predicted ratio from B1 is `ε/ρ²`.
- **Baseline / intervention:** tangential error vs radial error at matched `||Δ||_F`.
- **Matched null:** 25 random isotropic directions at matched norm.
- **Kill gate:** radial/tangential KL ratio `> 1/10`, or radial worse than the isotropic null.

### Strike 3 (`Moissanite-Labs/interp`) — Exact winner-interval scheduling
- **Hypothesis:** the exact half-line breakpoints `t* = −a_ij/b_ij` plus the endpoint sets predict the full winner set with no interior-only surprise outside `C_*`.
- **Equation:** `W(t) ⊆ A ∪ B' ∪ C_*` with exact pair breakpoints; denominator `q + 2ct + kt²`.
- **Baseline / intervention:** 5-point sampled grid vs evaluation only at exact breakpoints `∪ {0,1}`.
- **Matched null:** random breakpoints with the same count.
- **Kill gate:** any token winning at an exact interval outside `A ∪ B' ∪ C_*`, or any win–loss–win on a `1000`-point exact grid.

### Strike 4 (`Moissanite-Labs/quant`) — 4:1 exchange prediction on a third family
- **Hypothesis:** `S_G < S_V < 4S_G` from isolated 2-bit KL predicts `G3_V3 < G2_V4 < G4_V2`; it already holds on B and I.
- **Equation:** `Δ(3,3 → 4,2) = (3/4)2^{-6}(4S_V − S_G)`, `S_i ≈ 16 K_i(2)` in the high-rate model.
- **Baseline / intervention:** `G3_V3` vs `G4_V2`/`G2_V4` at equal nominal bits.
- **Matched null:** Gate/Value labels swapped in the prediction.
- **Kill gate:** the predicted ordering fails on a third checkpoint, or the KL gap changes sign.

### Strike 5 (`Moissanite-Labs/quant`) — Inertia guard for mixed-precision block selection
- **Hypothesis:** blocks with a positive Schur complement `S_jj` can be pushed to 2-bit with no per-block KL increase; blocks with `S_jj < 0` cannot.
- **Equation:** `In(J^T A^T F_p A J) = In(F_p) = (V−1,0,1)` for `ε>0`; block certificate `In(M_jj)` vs `In(S_jj)`.
- **Baseline / intervention:** uniform 2-bit vs 2-bit on `S_jj ⪰ 0` blocks and 3-bit otherwise at equal total budget.
- **Matched null:** random block permutation with the same count.
- **Kill gate:** no KL improvement over uniform, or the certificate disagrees with measured per-block KL on `> 20%` of blocks.

---

## 5. Honest ledger

- **Proved/verified here:** exact resolvent form of the RMSNorm Jacobian and its `ε`-shifted kernel; Fisher = congruence of the holospheric projector with inertia `(V−1,0,1)`; Hellinger `4×` isometry; the `2^{-2b}` exchange theorem matching all six measured Gate/Value orderings; exact Kronecker risk identity and a strict proxy/true-risk ranking reversal; winner-interval exactness plus a preemption obstruction; Schur = Farkas = Strassen local unification with inertia additivity; exact interior MSE clipping optimum on a heavy tail.
- **Obstructed:** per-block separability of the down-projection risk (`Σ_a` non-diagonal); pairwise winner analysis without priority order; global Riemannian transfer of the preorder/Strassen structure; MSE-per-block as an explanation of the measured KL.
- **`FALSE_BEDROCK_SUSPECT`:** "all our math is holospheric" as a universal law; "clipping helps because MSE drops"; "the PPL dip proves a better distribution".
- **Open boundaries:** end-to-end full-`Σ_a` block selection; a measured Fisher sensitivity at 3 and 4 bits; cross-family (non-Qwen) replication of the exchange prediction; a Lean kernel check of the resolvent/congruence lemmas (not attempted here).
- **Scope:** CPU exact-rational verification only; no GPU timing, no packed-memory claim, no new forward passes on the checkpoints.

---

## 6. Verification receipt

| Item | Value |
|---|---|
| Script | `scripts/verify_w18bridge1_operators.py` (`SHA-256 3cb2ccc666914bcf7f913cce2a36f2c7899ec03b99bc94117be701ad677cf5e9`) |
| Exact checks | `345` (`B1 21`, `B2 43`, `B3 88`, `B4 6`, `B5 150`, `B6 14`, `B7 23`) |
| Arithmetic | `int`/`Fraction` only; `0` floats, `0` bare asserts, no `math` import |
| `3× R4` | `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` → byte-identical stdout `SHA-256 615b31aa9602c7aff4bec049b223d4db70f852ccf8fb883a34e2b419676568b9` |
| Verdict | `PASS` in all three modes |
