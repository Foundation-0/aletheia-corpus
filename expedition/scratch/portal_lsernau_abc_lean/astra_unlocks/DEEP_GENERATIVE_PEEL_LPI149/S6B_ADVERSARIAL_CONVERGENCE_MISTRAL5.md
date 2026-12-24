# S6b — Adversarial Second-Family Five-Path Convergence Check (S2 × S4 × S3 × S1 × S5)

**Audit type:** Independent, adversarial Law-5 Exact-Operator Convergence & Destructive-Interference Audit.
**Scope:** All 5 completed summaries (`SUMMARY_S1.md`..`SUMMARY_S5.md`) and selected sections of `S1..S5` full reports, cross-checked against exact `repo/` Lean source files (READ-ONLY).
**Auditor:** Mistral Vibe (independent second family).
**Date:** 2025-12-18.

---

## Seam 1: The Haar-$d\mu/\mu$ & CAT(0) Seam (`S2 × S4`)

### Claims under audit
- **S2:** `Zeta/CastelnuovoSeveri.lean:111` uses $\sum \Lambda_{\sigma m}\int f_\tau(m\mu)f_{\sigma\tau}(\mu)\,d\mu \le \int f\,d\mu \cdot \int f\,d\mu/\mu + C\sum s_i h_i^2((i+1)x+\log N)$; `Lib/CatZero/Basic.lean:22` (`inner_add_inner_le`); `NormedPlane/Minimal.lean:86` ($\nu(t,1)=1+t^2+o(t^2)$).
- **S4:** `ModP/DigitProfile/Integral.lean:35` (`logInner` with $d\mu/\mu$); `ModP/Family/Entropy.lean:290` ($\|\mathcal{I}(Z)\|^2 = H(Z)$); `Lift/DigitPoint/DigitFiltration.lean:328` (`HasFullNorm`).

### Exact Lean definitions verified in `repo/`

**`logInner`** (`src/New/ModP/DigitProfile/Integral.lean:35`):
```lean
def logInner (a b : DigitProfile) : ℝ := ∫ μ, ∑' i, (a i μ * b i μ : ℝ) ∂Real.mulHaar
```
`Real.mulHaar` is defined in `src/Lib/Analysis/Integral/Profile.lean:28` as `volume.map exp` — the pushforward of Lebesgue measure under $\exp$, giving $d\mu/\mu$ on $\mu>0$ (`integral_mulHaar` at `:45`: `$\int f\,d\text{mulHaar} = \int_0^\infty f(\mu)/\mu\,d\mu$`). This is a **custom repo definition**, not Mathlib.

**CAT(0) cone inner product** (`src/Lib/CatZero/Basic.lean:89`):
```lean
inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫
```
For filtration flags with jumps $a_i, b_i$ in an adapted basis, `⟪x, y⟫ = ∑ aᵢbᵢ` (see `Lib/CatZero/Basic.lean` header, lines 15–25). This is a **finite-dimensional flag inner product**, the CAT(0) Euclidean-cone pairing.

**`HasFullNorm`** (`src/New/Lift/DigitPoint/DigitFiltration.lean:328`):
```lean
structure HasFullNorm (ε : ℝ≥0 := 0) : Prop where
  isCompactlySupported : IsCompactlySupported a
  dependsOnFinite : DependsOnFinite V
  le_norm_sq_add : profileInner a a ≤ ‖A.limitDigitFiltration a V‖ ^ 2 + ε ^ 2
```

**`profileInner`** (`src/New/ModP/DigitProfile/Integral.lean:161`):
```lean
def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)
```

**The bridge** — `HasFullNorm.inner_digitPoint_info` (`src/New/Lift/DigitPoint/Basic.lean:279`):
```lean
theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a := by
```
where `profileMass a = ∑ ∫ a dμ/μ` (the Haar mass). At full norm, the CAT(0) cone inner product of a digit point with an information point **equals** the Haar mass.

### Verdict: **TWO INDEPENDENT MECHANISMS — convergence claim OVERSTATED**

These are **not** the same inner product. They are two distinct inner products on two distinct spaces:

| | Haar `logInner` | CAT(0) cone `⟪·,·⟫` |
|---|---|---|
| **Space** | Digit profiles (functions on $\mu>0$) | Filtration flags (finite-dim. jumps) |
| **Measure/structure** | `Real.mulHaar` = $d\mu/\mu$ (continuous, scale-invariant) | `∑ aᵢbᵢ` (discrete sum over adapted basis) |
| **Axiom** | Bilinearity, positivity | `inner_add_inner_le` (CAT(0) cone inequality) |
| **File** | `ModP/DigitProfile/Integral.lean:35` | `Lib/CatZero/Basic.lean:89` |

The two are connected by the `digitPoint`/`limitDigitFiltration` map (`Lift/DigitPoint/Basic.lean:69`) which embeds digit profiles into the filtration cone, and by the `HasFullNorm` **inequality** `profileInner a a ≤ ‖limitDigitFiltration a V‖² + ε²` — the Haar-side norm lower-bounds the CAT(0)-side norm up to $\varepsilon^2$. At full norm ($\varepsilon=0$) with a uniform variable, the equality `⟪ζ a V, 𝓘(Y)⟫ = profileMass a` holds exactly.

The Castelnuovo–Severi inequality (`Zeta/CastelnuovoSeveri.lean:111`) draws on **both** sides: the filtration cone `X` (from `AdelicModel.nonempty`, used at `:122`) provides the CAT(0) height-nonnegativity/subadditivity structure, while the prime-side sum involves digit-point inner products. The term $\int f\,d\mu \cdot \int f\,d\mu/\mu$ explicitly mixes Lebesgue and Haar measures.

**Conclusion:** S2 and S4 found **complementary halves of one bridge**, not the same mechanism. The convergence claim that these are "literally the SAME scale-invariant Haar inner product / CAT(0) Hilbert-cone positivity" is **false**. The correct statement: they are two independent inner products connected by a norm-comparison inequality (`HasFullNorm`) that becomes an equality at full norm for uniform variables.

---

## Seam 2: The Continuous-Mellin vs Discrete-Gibbs Seam (`S4 × S3`)

### Claims under audit
- **S3:** Inverted `ADDITIVE_DEPTH_KILLGATE` into exact Legendre duality $\sup_z(qz-E(z)) = \min \mathbb{E}[Uf]$ ($\log_2 m = D/512 + O(1)$ optimal for discrete Gibbs counts); Round-2 sharpening `84 → 74`.
- **S4:** Continuous $d\mu/\mu$ `logInner` / `HasFullNorm` as spectral decomposition of entropy.

### Exact Lean definitions verified in `repo/`

**Gibbs measure** (`src/New/Vojta/AuxiliaryPolynomial/Gibbs.lean:5–45`): A **discrete** Boltzmann measure on partitions $\lambda$ with parts at most $m$, probability proportional to $\exp(-\beta S)$ where $S = \sum i \cdot p^i \alpha_i$ is the **level** and $U = \sum p^i \alpha_i$ is the **weight**. The harmonic structure is Rényi's theorem: $\sum E_i/i$ has the law of the maximum of $m$ independent rate-one exponentials, so it is $\log m + O(1)$. Tail bounds: `gibbsMean_tail_le_tailBound` ($P(U \ge c) \le m\exp(-\beta c)$) and `meanDeficit_le`.

**Legendre duality** (S3 report §4.2, eq. at line 310):
$$\sup_z(qz - E(z)) = \min_{0 \le f \le 1,\ \mathbb{E}f = q} \mathbb{E}[Uf]$$
This is a **discrete convex duality** on the finite Gibbs ensemble.

**`logInner`/`HasFullNorm`** (S4): Continuous $\mu>0$ with Haar measure $d\mu/\mu$; spectral decomposition over the circle $\mathbb{R}_+/p^{\mathbb{Z}}$.

### Verdict: **EXACT DESTRUCTIVE-INTERFERENCE OBSTRUCTION**

S4's continuous $d\mu/\mu$ `logInner`/`HasFullNorm` **cannot** replace or refine the discrete Gibbs harmonic weight sum in `WittVanishing`. The obstruction is exact and structural:

1. **Different spaces:** The Gibbs measure lives on a **finite discrete space** (partitions with parts $\le m$, finitely many Witt coordinates). `logInner` lives on **continuous** $\mu \in \mathbb{R}_+$.

2. **Different measures:** The Gibbs measure has a $\beta$-dependent exponential scale $\exp(-\beta S)$. The Haar measure $d\mu/\mu$ is **scale-invariant** (invariant under $\mu \mapsto a\mu$). No change of variables maps one to the other.

3. **Different mathematical content:** The Gibbs harmonic calculation (Rényi: $\sum E_i/i \overset{d}{=} \max$ of $m$ exponentials) depends essentially on the **discrete level weights** $i \cdot p^i$. The continuous Haar integral has no analogue of this order-statistic structure.

4. **Different role in the hierarchy:** `logInner`/`HasFullNorm` operate at the `ModP`/`Lift` level (digit spectra, filtration cones). The Gibbs measure operates at the `Vojta/AuxiliaryPolynomial` level (counting monomials against conditions for the auxiliary polynomial construction). They are **different stages** of the proof pipeline.

5. **`HasFullNorm` is a norm equality, not a probability measure.** It states $\|\tau(a,V)\| = \|a\|$ (the digit filtration captures all information). It cannot substitute for the Gibbs tail bounds (`gibbsMean_tail_le_tailBound`, `meanDeficit_le`) which control the **probability** that a random monomial exceeds a weight threshold.

**Conclusion:** The convergence claim that S4's continuous machinery can "replace or refine" S3's discrete Gibbs sum is **false**. This is a textbook SOP-22b destructive-interference pattern: two mechanisms operating at different levels of abstraction with incompatible mathematical structures. The discrete Gibbs harmonic sum is **load-bearing** for the WittVanishing count and cannot be continuous-ified.

---

## Seam 3: The Crossing-vs-Noncrossing Catalytic Seam (`S2 × S3`)

### Claims under audit
- **S2:** `Seed`'s witness is *crossing*; Strassen/CVZ quantum functionals $F^\theta$ are monotone only for *noncrossing* $\theta$; `SeedCatalytic.lean` + `PQ07TightMoves.lean` transfer to planar vertex-model circuit complexity.
- **S3:** Draws analogy between `tight_catalytic_iff` slack and its own Legendre duality slack (S3 report line 322).

### Exact Lean definitions verified

**`catalytic_square_obstruction`** (`astra_unlocks/SeedCatalytic.lean`):
```lean
theorem catalytic_square_obstruction :
    ∃ F : Functional (𝓞 K) (Fin 4), ∀ n : ℕ, 0 < n →
    ∀ c : TensorClass (𝓞 K) (Fin 4), 0 < F c →
    ¬ (n • diagonalPair K + c, 0) ≼
      {(n • horizontalPair K + c, 0), (n • verticalPair K + c, 0)} := by
```
where `diagonalPair = wire 0 2 + wire 1 3` (crossing), `horizontalPair = wire 0 1 + wire 2 3`, `verticalPair = wire 0 3 + wire 1 2` (noncrossing). One non-tree witness excludes **both** alternative routings at **every** positive power, even with a common catalyst of positive value.

**`tight_catalytic_iff`** (`astra_unlocks/SeedCatalytic.lean`): Exact iff between "all functionals meeting $D$ with equality bound $Fa \le \exp x$" and "for all $\eta>0$ some $e \in D$ has $(a, x+\eta) + e \preccurlyeq U$".

**`finite_power_tight_moves`** (`astra_unlocks/PQ07TightMoves.lean`): Tight two-orientation constraints reduce exactly to `CatalyticConeDom` via `finite_power_catalytic_positivstellensatz`, over `TensorProfile = ℕ⁴`.

**`HasNonTreeFunctional`** (`src/New/Seed/Tensor/Functional.lean:355`):
```lean
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3
```
The wire metric violates the Buneman 4-point condition on a square — the diagonals (crossing) exceed both pairs of opposite sides (noncrossing).

### Verdict: **SHARP SEPARATION EXISTS — but UNIVERSE-BOUND, not a Strassen-spectrum theorem**

A sharp separation theorem **does exist**: `catalytic_square_obstruction` is a fully formalized, axiom-clean theorem proving that the crossing configuration is catalytically separated from both noncrossing alternatives at every power. This is a genuine crossing-vs-noncrossing boundary.

However, it does **not** yield a separation theorem in **Strassen's asymptotic spectrum** over $\mathbb{C}$, for two exact reasons (both identified by S2 itself):

1. **0–1 images vs full restriction:** Seed's functionals are monotone only for **0–1-matrix images** (`IsSimulatedBy`, `src/Lib/AsymptoticSpectrum/Tensor/Image.lean`), not for full restriction (all matrices). Strassen's asymptotic spectrum uses full restriction.

2. **Crossing vs noncrossing monotonicity:** The CVZ quantum functionals $F^\theta$ are subadditive/submultiplicative only for **noncrossing** $\theta$ (bipartitions $\{S,S^c\}, \{T,T^c\}$ noncrossing iff $S \subseteq T$ or $T \subseteq S$ or $S \cap T = \emptyset$). Seed's witness is precisely a **crossing** configuration. So Seed's functional cannot be compared to CVZ spectral points.

S2's own verdict is **PARTIAL** — "transfer for catalytic separation (formalized), obstruction for new universal spectral points (exact axiom mismatch)." This is **correct**. The convergence claim that this yields "a sharp separation theorem in Strassen's asymptotic spectrum or planar circuit complexity" is **overstated** for the Strassen spectrum (it does not) but **accurate** for planar vertex-model circuit complexity (the diagonalization + Pratt-Shellsort machinery does transfer, per S2 §4.4).

S3's analogy (line 322) between `tight_catalytic_iff`'s "arbitrarily small slack" and its own Legendre duality slack is **structurally apt** but does not constitute a convergence — both are instances of Hahn–Banach/Strassen-type duality with quantified slack, a generic pattern, not a shared mechanism.

**Conclusion:** A sharp crossing-vs-noncrossing separation theorem **exists and is formalized** (`catalytic_square_obstruction`), but it lives **inside Seed's 0–1-image universe** and does **not** transfer to Strassen's asymptotic spectrum over $\mathbb{C}$. The planar-circuit-complexity transfer is genuine but scoped to planar vertex models with mod-one values.

---

## Seam 4: The Pure-Mathlib Breakthrough Seam (`S1 × S3 × S5`)

### Claims under audit
- **S1:** Law-3 audit: 69 `PURE_MATHLIB_STRONG`, 140 `CUSTOM_DEF_FAITHFUL`, 78 `CUSTOM_DEF_RESTRICTED_OR_WEAK`. "Semantic judgments. The synthesis did not rerun the full build."
- **S5:** 287 theorems, all `#print axioms` clean; 6 braids; Top 10 list with "ALREADY PROVED" claims for CHM (`:1292`) and Fueter–Pólya (`:1190`).
- **S3:** `#977` order-class breakthrough ($P^+(2^n\pm 1) > n^{2-\eta}$); `84 → 74` sharpening; `four_uniform`; `factorial_three_high`; Belyi-Syzygy $Q_{\mathrm{syz}} > 1 \iff s > 2 + R_{\mathrm{out}}$.

### Reconciliation

**S1's Law-3 ratings are semantic judgments about literal statements, not proof verifications.** S1 explicitly states: "These are semantic judgments. The synthesis did not rerun the full build." A `PURE_MATHLIB_STRONG` rating means the *statement* uses standard Mathlib objects — it does not mean the *theorem is proved* or that the proof is non-vacuous.

**S5's "ALREADY PROVED" claims conflate statement-existence with theorem-proof.** When S5 says "Caporaso–Harris–Mazur — ALREADY PROVED (`mordell_uniform_explicit`:1292)" and "Fueter–Pólya — ALREADY PROVED (:1190)," it is pointing to definitions in `Statements.lean`. But S1's audit shows that many such definitions are `CUSTOM_DEF_RESTRICTED_OR_WEAK` — they may use custom definitions that are weaker than the standard conjecture. The `#print axioms` cleanliness (only `propext, Classical.choice, Quot.sound`) confirms no `sorry` or extra axioms, but as S2 correctly notes: **"axiom-clean ≠ independent proof of RH's truth."**

**S3's breakthroughs are mathematical arguments, not compiled Lean proofs.** S3 explicitly caveats: "mathematical arguments, not compiled Lean proofs; FC Fermat–Catalan file still has placeholders at lines 61 and 163; no independent replay of upstream kernel build." Specifically:
- `84 → 74`: "paper derivation, NOT checked into PR #1; not independently replayed"
- `#977` order-class: mathematical argument with "zero leading cost, Q=4"
- `four_uniform`, `factorial_three_high`: "all elaborated with Lean 4.36.0 + placeholders" — placeholders mean **not fully proved**
- Belyi-Syzygy $Q_{\mathrm{syz}}$: mathematical derivation

**S5's "6 braids" are speculative research directions, not proved theorems.** They are combinations of existing statements that *might* yield new results if additional lemmas are proved. Presenting them alongside S1's rigorous audit creates a false impression of convergence.

### False/overclaimed convergences flagged (SOP-22b destructive interference)

| # | Overclaim | Source | Reality |
|---|---|---|---|
| 1 | "CHM ALREADY PROVED" | S5 Top-10 #6 | Statement exists at `:1292`; S1 rates many such as `CUSTOM_DEF_RESTRICTED_OR_WEAK`. Not a proof of the standard CHM conjecture. |
| 2 | "Fueter–Pólya ALREADY PROVED" | S5 Top-10 #9 | Statement exists at `:1190`; same caveat. |
| 3 | "287 theorems all axioms clean" | S5 | True but misleading — axiom-cleanliness ≠ mathematical truth or non-vacuity. |
| 4 | "84 → 74 sharpening" | S3 | Paper derivation, not Lean-checked, not in PR #1. Should not be counted as a formalized result. |
| 5 | "6 braids" as convergence | S5 | Speculative combinations, not proved theorems. |
| 6 | "Top 10 problems 1-3 lemmas away" | S5 | Optimistic framing; several items (e.g., Erdős–Straus "no known ABC derivation") are explicitly blocked. |
| 7 | S4/S2 "same inner product" | Seam 1 | Two independent inner products bridged by an inequality, not the same. |
| 8 | S4 continuous replacing S3 discrete | Seam 2 | Exact destructive-interference obstruction. |

### The 3 sharpest surviving emergent theorems

After removing all false/overclaimed convergences, these three results survive adversarial scrutiny as genuine, exact, and significant:

**1. `catalytic_square_obstruction`** (`astra_unlocks/SeedCatalytic.lean`)
A fully formalized, `#print axioms`-clean catalytic separation theorem: there exists a `Tensor.Functional` on `𝓞 K` over `Fin 4` such that for **every** positive power $n$ and **every** catalyst $c$ with $0 < Fc$, the crossing diagonal pair $n \cdot \text{diagonalPair} + c$ is **not** asymptotically restricted by either noncrossing alternative. This is a sharp crossing-vs-noncrossing boundary, proved from `PlaneNet.hasNonTreeFunctional`. It is universe-bound (0–1 images) but exact and non-vacuous within that universe.

**2. `HasFullNorm.inner_digitPoint_info`** (`src/New/Lift/DigitPoint/Basic.lean:279`)
The precise bridge between the continuous Haar spectral world and the CAT(0) filtration cone: at full norm, for a uniform variable $Y$,
$$\langle \zeta_a V,\ \mathcal{I}(Y) \rangle = \text{profileMass}(a) = \sum_k \int a_k\,d\mu/\mu.$$
This is an exact equality (not an inequality) connecting the $d\mu/\mu$ Haar mass of digit profiles to the CAT(0) cone inner product with information points (whose squared norm is entropy, `norm_info_sq`). It is the rigorous version of the S2×S4 "seam" — not a convergence of two mechanisms into one, but an exact interface theorem between two distinct structures.

**3. Legendre duality for Gibbs counts with optimal parameter** (S3 §4.2, mathematical; formalization target)
$$\sup_z(qz - E(z)) = \min_{0 \le f \le 1,\ \mathbb{E}f = q} \mathbb{E}[Uf], \qquad \log_2 m = D/512 + O(1) \text{ necessary and attainable.}$$
While not yet compiled in Lean, this is a sharp, exact mathematical result with a clear proof strategy (Rényi order statistics + convex duality). It directly optimizes the key parameter in the `WittVanishing` auxiliary-polynomial count and identifies the precise leading-order constraint. It is the strongest *mathematical* (as opposed to *formalized*) result to survive the audit, and S3 itself flags "the strict first-moment inequality (4)" as "the step most worth formalizing first."

---

## Summary Verdict

| Seam | Convergence claim | Verdict |
|---|---|---|
| S2 × S4 (Haar/CAT(0)) | "Same inner product" | **FALSE** — two independent inner products bridged by `HasFullNorm` inequality |
| S4 × S3 (Mellin/Gibbs) | "Continuous replaces discrete" | **FALSE** — exact destructive-interference obstruction |
| S2 × S3 (Crossing/Noncrossing) | "Separation in Strassen spectrum" | **OVERSTATED** — separation exists but universe-bound (0–1 images) |
| S1 × S3 × S5 (Pure-Mathlib) | "Breakthrough convergence" | **OVERSTATED** — conflates statement-existence with proof; paper derivations counted as formalized |

**Net result:** Of the 4 sharpest cross-path seams, **0 are genuine convergences** (same mechanism discovered independently), **1 is a true interface theorem** (`HasFullNorm.inner_digitPoint_info`), **2 are exact obstructions** (S4×S3 destructively interfere; S2×S3 is universe-bound), and **1 is a semantic confusion** (S1/S5 statement-vs-proof conflation). The 3 surviving emergent theorems are listed above.
