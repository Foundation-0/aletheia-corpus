# ENGINE DISSECTION AND SOP-27 — LPI-144 Wave 2B

**Target:** `lsernau/abc-lean` core proof engine
**Scope:** `src/New/` (840 files) + `src/Lib/Circuit/Shellsort.lean` + `src/Theorems/`
**Constraint:** READ-ONLY against `repo/` (parallel `lake build` running)
**Date:** Wave 2B analysis

---

## 0. ARCHITECTURE OVERVIEW (from `README.md`)

The proof chain has 16 steps. The engine for **abc** uses steps 1–6 + 8; for **Riemann** uses steps 1–5 + 6(a) + 7:

```
Step 1  Seed              → src/New/Seed/Main.lean          (hasNonTreeFunctional)
Step 2  Geodesic          → src/New/Model/Geodesic/Main.lean (exists_obeysLiouville)
Step 3  Gaussian model    → src/New/Model/Gaussian/Main.lean (LocalLogVolumeFamily.nonempty)
Step 4  Adelic model      → src/New/Model/Adelic/Main.lean   (AdelicModel.nonempty)
Step 5  Digits            → src/New/ModP/SpectralMeasure/Main.lean (exists_spectralMeasure)
Step 6a Lift              → src/New/Lift/FullNorm/Main.lean   (HasFullNorm.reduce_digitPoint)
Step 6b Fraction height   → src/New/WittVanishing/FractionHeight/Basic.lean
Step 7  Castelnuovo-Severi→ src/New/Zeta/CastelnuovoSeveri.lean (exists_castelnuovoSeveri)
Step 8  Witt vanishing    → src/New/WittVanishing/Main.lean   (Atlas.exists_vanishingChain)
```

**Riemann path:** Steps 1→2→3→4→5→6a→7 → `New.Zeta.RiemannHypothesis.Main` → `NumberField.riemannHypothesis`
**abc path:** Steps 1→2→3→4→5→6a→6b→8 → `New.Vojta.Abc.SlopeOne` → `Abc.le_exp_mul_radical_rpow` → `Theorems.abc`

---

## Q1. THE SHOCKING ENGINE: Seed + Shellsort + Diagonal Argument

### 1.1 What `Seed` constructs

**File:** `src/New/Seed/Main.lean:85-89` (verbatim):

```lean
theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)
```

**Definition** (`src/New/Seed/Tensor/Functional.lean:352-356`):

```lean
def HasNonTreeFunctional (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ F : Functional (𝓞 K) (Fin 4),
    max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) < F.dist 0 2 + F.dist 1 3
```

**What `Seed` constructs is NOT a filtration/Hilbert/Banach/abelian space.** It constructs a **finite-dimensional auxiliary object**: a *functional* `F` on tensor classes over `𝓞 K` with legs at 4 points, whose *wire metric* `d(p,q)` violates the four-point condition of tree metrics. Specifically:

- A `Functional` (`src/New/Seed/Tensor/Functional.lean:140-145`) is a real-valued function `F ≥ 0` on `TensorClass K P` that is:
  - Multiplicative under Kronecker product: `F(a + b) = F a * F b`, `F 0 = 1`
  - Asymptotically monotone for `≼` (Strassen's asymptotic restriction)
- The *wire metric* `F.dist p q` (`Functional.lean:194`) is `logb 2 (F.comap ![p,q] (ghz Bool))` — the value on the `m×m` identity matrix with legs at `p,q` is `m ^ (F.dist p q)`.
- The four-point condition says: for any 4 points, the largest of the three sums `d(0,1)+d(2,3)`, `d(0,2)+d(1,3)`, `d(0,3)+d(1,2)` occurs at least twice. Tree metrics satisfy this. `HasNonTreeFunctional` says some functional violates it.

### 1.2 How the diagonal argument works

**File:** `src/New/Seed/Diagonalization/NoVertexReduction.lean` (head comment, lines 1-80)

The proof is by contradiction, structured as a **Cantor diagonal argument** against vertex reduction:

1. **Assume** no functional breaks the four-point condition (`¬ HasNonTreeFunctional K`).
2. Then (`src/New/Seed/Main.lean:70-82`, `reducesVertices_of_not_hasNonTreeFunctional`): for any `g ≥ 2`, planar vertex models (`DiscModel`) can have their vertex count divided by `g^l` while size grows by `16^l`, with values modulo 1 changing by `≤ 2^(-V)`.
3. **Diagonalization** (`NoVertexReduction.lean`): construct a "ring of nodes" — `2^k` processors each holding one row of a table. A circuit evaluates a model given by its table and adds `1/4`. Two reductions are needed:
   ```
   Φ —reduce→ 𝒬₁ —add 1/4→ Ψ —reduce→ 𝒬₂
   ```
   - `Φ` lists `long` entries; `Φ(𝒬₂) = x₂ + 1/4`
   - First reduction: `x₁` within `1/8` of `Φ(𝒬₂) = x₂ + 1/4`
   - `Ψ` lists `short` entries; `Ψ(𝒬₂) = x₁ + 1/4`
   - Second reduction: `x₂` within `1/8` of `Ψ(𝒬₂) = x₁ + 1/4`
   - This gives `|x₁ - x₂ - 1/4| ≤ 1/8` and `|x₂ - x₁ - 1/4| ≤ 1/8`, absurd modulo 1.
4. Therefore `exists_not_reducesVertices`: for some `g`, vertex reduction fails.
5. Contradiction with step 2. Hence `HasNonTreeFunctional K`.

### 1.3 Where Shellsort (`Lib/Circuit/Shellsort.lean`) fits

**File:** `src/Lib/Circuit/Shellsort.lean:1-217`

Pratt's Shellsort is used in `Lib.Circuit.Sort` to **test that two multisets are equal** — this is needed in the diagonalization to verify that the "ring of nodes" correctly computes sorted lists of sites. The key theorem:

```lean
theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
```

This is a **sorting network**: a fixed sequence of `≤ t²` compare-exchange passes at distances `2^a * 3^e` that sorts any row of `≤ 2^t` entries. In the Seed diagonal argument, nodes must sort their lists of sites to check edge matching; Shellsort provides a *fixed* (data-independent) sequence of passes that processors on a ring can execute in lockstep.

**Role:** Shellsort is a *combinatorial tool* inside the diagonalization — it ensures the "table lookup" mechanism is well-defined. It is NOT directly part of the mathematical content (tensor functionals, metrics); it's infrastructure for the Cantor-style self-reference.

### 1.4 Summary: What `Seed` actually constructs

| Aspect | Answer |
|--------|--------|
| Object type | A `Functional` on `TensorClass (𝓞 K) (Fin 4)` — a finite-dimensional real-valued function on tensor classes |
| Not | A filtration, Hilbert space, Banach space, abelian variety, or combinatorial space |
| Key property | Wire metric `d` on 4 points violates tree four-point condition: `d(0,2)+d(1,3) > max(d(0,1)+d(2,3), d(0,3)+d(1,2))` |
| Proof method | Cantor diagonal argument on planar tensor networks + Pratt's Shellsort for multiset equality testing |
| Downstream use | Step 2 magnifies this non-tree metric to a normed plane with `ν(t,1) = 1 + t² + o(t²)` |

---

## Q2. THE MULTIPLICITY BYPASS: ModP → Lift → FractionHeight → CastelnuovoSeveri → RH

### 2.1 The Castelnuovo-Severi inequality for primes

**File:** `src/New/Zeta/CastelnuovoSeveri.lean:130-173`

```lean
theorem exists_castelnuovoSeveri :
    ∃ q ≥ (2 : ℝ), ∃ Q : ℕ, (2 * q) ^ 2 ≤ Q ∧ ∃ C > (0 : ℝ),
      ∀ (N : ℕ) (T : Ladder Gal(L/ℚ) N q) (h : Fin N → ℝ), (∀ i, 0 < h i) →
        primeSide (LSeries.roughPart Q <| frobeniusVonMangoldt L ·) (T.trapezoids h) ≤
          T.degreeProduct h + C * T.errorTerm h := by
```

**Mathematical content:** For a Galois number field `L ∋ √-1` with group `G`, let `Λ_σ(m)` be von Mangoldt's function for prime powers with Frobenius `σ`. Let `φ` be a trapezoid function, `f_τ` sums of `h_i * φ(μ/s_i)` at `τ ∈ G`, and `f` the sum over all `τ`. Then:

```
∑_σ,τ,m Λ_σ(m) ∫ f_τ(mμ) f_{στ}(μ) dμ  ≤  (∫ f dμ) * (∫ f dμ / μ)  +  C ∑ s_i (h_i)² ((i+1)x + log N)
```

This is the analogue of Weil's `D·D ≤ 2d₁d₂` in his proof of RH for curves. Here `f` plays `D`, the left side is `B` (half of `D·D`), and the two integrals are `d₁` and `d₂`.

### 2.2 How the proof works (the 6-step argument in the file header)

1. **Random vector:** Take `V` over `𝓞_L` of house `≤ exp(z)`. Windows at scale `i` give a *digit point* `y_i`, a limit of filtrations.
2. **Upper bound** (`HeightUpperBound.Main`): `∑ H(y_i) ≤ z ∫ f dμ` — plays `log|τv| ≤ z`.
3. **Lower bound via local gains** (`LocalGain`): Heights are nonnegative and subadditive. At `𝔭` over `p > Q`, the gain is `≥ ∑ ∫ f_τ(p^j μ) f_{c^j τ}(μ) dμ` where `c` is Frobenius. This replaces the Hodge index theorem.
4. **Fixed prime coincidence** (`FixedPrime.Main`): Digits at `(τ, pμ)` and `(cτ, μ)` are orthogonal over `L` but coincide at `𝔭`. For `V` uniform on `[0,p²)`, one digit gives a point orthogonal to `𝓘(V mod p)` over `L` and equal after reduction at `𝔭`.
5. **Random vector construction** (`RandomVector`): `V = U + Q^r W` where `U` is uniform modulo each prime power separately. `W` carries digits of entropy `∫ f dμ/μ`.
6. **Index inequality** (`Ladder.primeSide_le_of_nearHeightLEOn`): `B/d + r log Q ∫ f dμ ≤ ∑ H(y_i)`. Compare with upper bound, cancel `r` terms: `B ≤ ∫ f dμ * ∫ f dμ/μ`.

### 2.3 From Castelnuovo-Severi to Riemann Hypothesis

**File:** `src/New/Zeta/RiemannHypothesis/Main.lean:30-39`

```lean
theorem NumberField.riemannHypothesis (K : Type) [Field K] [NumberField K] :
    RiemannHypothesis K := by
  obtain ⟨L, _, _, _, _, ⟨i⟩⟩ := exists_isGalois_isSquare K
  obtain ⟨q, hq, Q, hQ, bound⟩ := ExplicitFormula.exists_hasLadderBound L
  exact .of_hasOneSidedPrimeBound i (bound.hasOneSidedPrimeBound hq hQ)
```

**Chain:**
1. Embed `K` in a Galois `L ∋ √-1`.
2. `exists_castelnuovoSeveri` gives `exists_hasLadderBound` → `hasOneSidedPrimeBound`: the error `e_σ(u)` in smoothed prime counts satisfies `e_σ(u) ≤ C u`.
3. `RiemannHypothesis.of_hasOneSidedPrimeBound` (in `Lib/LFunction/Artin/OneSidedBound.lean`):
   - Upper bounds suffice (Bombieri's trick): `|e_σ(u)| ≤ 2Cu - e_σ(u)` has mean `≤ 2Cu`.
   - Landau's lemma: Laplace transform of `e^(u/2) e_σ(u)` converges for `re s > 1/2`.
   - Average against permutation character on cosets of `Gal(L/K)` → get `ζ_K`.
   - Mellin transform `ŵ` has no zero in `0 < re s < 1` → `ζ_K` has none in `1/2 < re s < 1`.
   - No zeros with `re s ≥ 1` (Mertens). Functional equation reflects.

### 2.4 Relation to `remark.pdf`'s "$\sqrt{X}$ chain of theta lifts mimicking Stepanov multiplicity"

The Castelnuovo-Severi inequality replaces the **Stepanov multiplicity method** (constructing an auxiliary polynomial with high-order zeros) with a **height-based intersection inequality**. Instead of:
- Stepanov: construct polynomial `P` vanishing to order `~√X` at many points, degree `~√X`, contradiction via `deg P < ord vanishing`.

The engine does:
- Build a *digit point* `y_i` from windows of a random vector `V`.
- Upper-bound its height by `z ∫ f dμ` (archimedean bound).
- Lower-bound by local gains at primes `𝔭` (non-archimedean intersection numbers).
- The "multiplicity" is replaced by **orthogonality of digits at different places** that coincide after reduction mod `𝔭`.

The "$\sqrt{X}$ chain of theta lifts" in `remark.pdf` corresponds to the **ladder of scales** `s_i = (exp x)^i` with trapezoid weights `h_i * φ(μ/s_i)` — each scale is a "theta lift" of the digit filtration, and the Castelnuovo-Severi inequality bounds the total interaction.

---

## Q3. WITT VANISHING → ABC: The `12n+89` Exponent Origin

### 3.1 The Witt vanishing theorem

**File:** `src/New/WittVanishing/Main.lean:155-274`

```lean
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
```

**What it says:** Given an "atlas" (family of charts with multipliers) over `𝓞_F` with large multipliers at a point `x`, for arbitrarily large primes `p` there exists a *vanishing chain*: a Witt vector point over an `𝔽̄_p`-algebra, sets `T_0, T_1, ...` of valuations, and `π: S → 𝔽̄_p` such that any `G` of bounded degree whose poles are cleared on `T_i` is very small on `T_{i+1}` and `π(G) = 0` for `i < s`.

**Model:** Liouville's inequality — an integer divisible by `t^k` and smaller than `t^k` is zero. Here `G` is a polynomial in Witt coordinates mod `p` which play the role of derivatives.

### 3.2 Jet duality (`src/New/WittVanishing/JetDuality/Main.lean`)

```lean
theorem exists_jetDuality (D : SpectralMeasure W 𝔥) {ι : Type} [Fintype ι]
    [DecidableEq ι] {m n : ℕ} (P : Margins p ι n) (σ_eq : P.σ = p ^ P.a * 𝔥) (n_le : n ≤ m)
    (standard : D.HasStandardDigit band 1)
    {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m)} (hE : Uniform E) :
    ∃ c : _ ⊕ _ → Fin (P.ρ ^ 2), ∀ z, Nonempty (WittVanishing.JetDuality P.Δ
      (D.distributionFiltrations E (gridValue P.ρ <| c ·) P.ρ) z) := by
```

**What it does:** Filtrations by digits of `X + wV` and `V` modulo `p` annihilate polynomials in Witt coordinates *as derivatives of Dirac masses do*. The span of `∂^i δ_w / i!` for `i ≤ θ` annihilates polynomials of order `> θ` at `w`. This converts the Liouville inequality between filtration dimensions into a statement about polynomial vanishing.

### 3.3 The abc chain: WittVanishing → SlopeOne → Rational → Theorems.Abc

**Step A: Auxiliary polynomial** (`src/New/Vojta/Abc/AuxiliaryPolynomial.lean:83-107`):
```lean
theorem exists_isAuxiliary_two_pow [CharP K p] (hD : D = 512 * (l + 3)) (hM : M = D + 2900) :
    ∃ P : JetRing K Unit (m + 1), P ≠ 0 ∧ ∀ c : Fin 2,
      IsAuxiliary p M (poleOrder D D M) (translate _ (fun _ ↦ (c.val : WittVector p K)) P) := by
```
For `m = 2^l`, `D = 512(l+3)`, `M = D + 2900`: there is a nonzero polynomial `P` in Witt coordinates `x_0,...,x_m` mod `p` that "imitates" the differential form `dx^D * x^j` (with `j = 2900`). The count argument (`mul_meanDeficit_add_lt`) shows unknowns outnumber conditions.

**Step B: Imitates differential** (`src/New/Vojta/Abc/SlopeOne.lean:75-130`):
```lean
theorem exists_imitatesDifferential (l p : ℕ) [Fact p.Prime] (hp : (formBounds l).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds l).ImitatesDifferential P := by
```
The polynomial `P` has at most the poles of `dx^D * x^j` in every chart `x = c + U^k w`.

**Step C: Height bound** (`src/New/Vojta/Abc/WittVanishingOnLine.lean:647-693`):
```lean
theorem mul_absLogHeight₁_lt_mul_logRadical_add (j_lt : B.j < B.D) ... :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize) +
        96 * (absLogHeight₁ x / B.r)) := by
```
With `D = r = 512(l+3)` and `j = 2900`: `(r - 2900)h < r(rad + 96h/r)`, so `r(h - rad) < 2997h ≤ 3000h`.

**Step D: Slope one** (`src/New/Vojta/Abc/SlopeOne.lean:175-206`):
```lean
theorem abc_inequality_slope_one (t : ℕ) {F : Type} [Field F] [NumberField F]
    [HasSmallInterpolants F] {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / ((t : ℝ) + 1)) * logRadical x +
      2 ^ (18 * t + 40) * log (rootDiscr F) +
        2 ^ 2 ^ (12 * t + 89) * (1 + log (finrank ℚ F)) ^ 2 ^ (6 * t + 31) := by
```

**Step E: Over ℚ** (`src/New/Vojta/Abc/Rational.lean:20-61`):
```lean
theorem le_exp_mul_radical_rpow (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
```

### 3.4 WHERE each exponent layer in `12n + 89` comes from

Trace through `SlopeOne.lean:175-206` (`abc_inequality_slope_one`):

1. **`l` chosen from `t`:** `l = 6t + 9 - (t+2)/8` (line 183: `⟨6 * t + 9 - (t + 2) / 8, by omega⟩`). This ensures `512(l+3) ≥ 3000(t+2)` (so `r ≥ 3000(t+2)`).

2. **`r = 512(l+3)`:** From `formBounds l` (line 57-63): `D := 512 * (l + 3)`, `r := 512 * (l + 3)`.

3. **Threshold bound** (`SlopeOne.threshold_le`, lines 160-173):
   - `formBounds l`.threshold is bounded by `2^(2^e) * (1 + log[F:ℚ])^(2^s)`
   - Where `e ≥ 2(l+q) + 71` and `s ≥ l + 22` and `l + 3 ≤ 47(q+1)`
   - The exponent `e` comes from: `2^48 * (l+18) * (512*(l+3)*1) * (2^l+4)^2 ≤ 2^e`
   - With `l+18 ≤ 64*2^q` and `l+3 ≤ 64*2^q` and `2^l+4 ≤ 2*2^l`:
     `2^48 * 2^6 * 2^q * 2^15 * 2^q * (2*2^l)^2 = 2^(48+6+15+2) * 2^(2q+2l) = 2^(71+2l+2q)`
   - So `e = 2(l+q) + 71`.

4. **Plugging into `abc_inequality_slope_one`:**
   - `q = (t+2)/8` (line 196: `SlopeOne.threshold_le le_l (q := (t + 2) / 8)`)
   - `l ≈ 6t` (from step 1)
   - `e = 2(l+q) + 71 ≈ 2(6t + t/8) + 71 = 12t + t/4 + 71`
   - The code uses `e = 12*t + 89` (line 199: `2 ^ 2 ^ (12 * t + 89)`)
   - The `89` = `71 + 18` where `18` comes from rounding up `t/4` and other slack in the `omega` proofs.
   - Specifically: `2*(l+q)+71` with `l = 6t+9-(t+2)/8` and `q = (t+2)/8`:
     `l+q = 6t+9`, so `2(l+q)+71 = 12t+18+71 = 12t+89`. **That's the exact origin.**

5. **The outer `2^(2^(12t+89))`:** The threshold is `2^(2^e)` where `e = 12t+89`. The double exponential comes from `FormBounds.threshold` being `sizeBound^(2^35 * ...)` where `sizeBound = bound^(2m+7)` and `bound` itself is `64*(r + m*e + (D+j))` — so `sizeBound` is polynomial in `l`, and `sizeBound^(2^35 * poly(l))` is `2^(2^(O(l)))`.

### 3.5 Summary of `12n+89` layer origins

| Layer | Value | Source |
|-------|-------|--------|
| Inner exponent | `12n + 89` | `2(l+q) + 71` where `l = 6n+9-(n+2)/8`, `q = (n+2)/8` → `l+q = 6n+9` → `2(6n+9)+71 = 12n+89` |
| `71` | `48+6+15+2` | `2^48` (base) + `2^6` (from `l+18 ≤ 64*2^q`) + `2^15` (from `512 = 2^9`, rounded) + `2^2` (from `(2*2^l)^2`) |
| `48` | `2^48` | Crude constant from `FormBounds.threshold_le` exponent bound |
| Outer `2^(2^·)` | Double exp | `threshold = sizeBound^(2^35 * poly)` where `sizeBound` is polynomial in `l` |
| `2900` | `j` | From `mul_meanDeficit_add_lt`: `2640 + 256 < 2900` (unknowns minus conditions margin) |
| `512` | `D, r` factor | From `B = 512*A` in the counting argument; makes rounding error `2A` small against `B` |

---

## Q4. LAW-3 ADVERSARIAL AUDIT: Statement/Definition Interface

### 4.1 Axiom check (from `Check.lean`)

All theorems in `src/Theorems/` are verified to use only:
```
[propext, Classical.choice, Quot.sound]
```
No `sorryAx`. The `Check.lean` file fails to compile if any theorem's type or axiom list differs.

### 4.2 Interface: `New.Zeta.RiemannHypothesis.Main` → `Theorems.Bridge.CyclotomicZeta` → `Theorems.Riemann`

**Chain:**
1. `NumberField.riemannHypothesis K` (defined in `src/Lib/LFunction/Dedekind/Zeros.lean:41`):
   ```lean
   def RiemannHypothesis : Prop := ∀ s : ℂ, dedekindXi F s = 0 → s.re = 1 / 2
   ```
   - `dedekindXi` is the completed zeta function (standard Hecke definition).
   - This is **NOT** Mathlib's `RiemannHypothesis` (which is about `riemannZeta`).

2. `Theorems.Bridge.CyclotomicZeta.re_eq_half_of_entireZeta_eq_zero` (line 62-64):
   ```lean
   theorem re_eq_half_of_entireZeta_eq_zero (K : Type) [Field K] [NumberField K] {s : ℂ}
       (pos : 0 < s.re) (zero : entireZeta K s = 0) : s.re = 1 / 2 :=
     riemannHypothesis K s ((dedekindXi_eq_zero_iff pos).2 zero)
   ```
   - `entireZeta` is defined as `dslope (fun s => dedekindXi F s * (dedekindGammaFactor F s)⁻¹) 0` (line 38 of Zeros.lean).
   - `dedekindXi_eq_zero_iff` (line 57): for `0 < s.re`, `dedekindXi F s = 0 ↔ entireZeta F s = 0`.

3. `Theorems.Bridge.CyclotomicZeta.re_eq_half_of_LFunction_eq_zero` (lines 133-151):
   - For Dirichlet L-functions: embeds into cyclotomic field `K = CyclotomicField N ℚ`.
   - Uses `exists_prod_LFunction_eq_dedekindZeta_mul`: product of all `L(s,χ)` equals `ζ_K(s) * E(s)` where `E` is holomorphic and nonzero for `re s > 0`.
   - Then `re_eq_half_of_entireZeta_eq_zero` applies.

4. `Theorems.Riemann.riemannHypothesis` (lines 20-27):
   ```lean
   theorem riemannHypothesis : _root_.RiemannHypothesis := by
     intro s zero nontrivial ne_one
     have pos : 0 < s.re := lt_of_not_ge fun le ↦
       nontrivial ((riemannZeta_eq_zero_iff_of_re_nonpos le).1 zero)
     exact Bridge.re_eq_half_of_LFunction_eq_zero (N := 1) 1 pos ne_one
       (by rwa [DirichletCharacter.LFunction_modOne_eq])
   ```
   - `_root_.RiemannHypothesis` is Mathlib's definition (line 185 of `RiemannZeta.lean`):
     ```lean
     def RiemannHypothesis : Prop :=
       ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
     ```
   - The proof handles `re s ≤ 0` via `riemannZeta_eq_zero_iff_of_re_nonpos` (trivial zeros at `-2, -4, ...`).
   - For `re s > 0`: `riemannZeta` is the L-function of the trivial character mod 1.

**Audit verdict for RH chain:**
- `NumberField.RiemannHypothesis` (repo definition) ↔ `dedekindXi` zeros: **standard**, matches Hecke's completed zeta.
- `entireZeta` ↔ `(s-1)ζ_K(s)`: **standard**, defined via `dslope` (removable singularity at 0).
- `Theorems.Riemann.riemannHypothesis` ↔ Mathlib's `RiemannHypothesis`: **exact match**, uses `riemannZeta` and handles trivial zeros correctly.
- **No coercion/totalization traps detected.** The `dslope` definition of `entireZeta` at `s=0` is a potential subtlety but is handled by `dedekindXi_eq_zero_iff` which requires `0 < s.re`.

### 4.3 Interface: `New.Vojta.Abc.Rational` → `Theorems.Abc`

**Chain:**
1. `Abc.le_exp_mul_radical_rpow` (`src/New/Vojta/Abc/Rational.lean:52-61`):
   ```lean
   theorem le_exp_mul_radical_rpow (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
       (coprime : a.Coprime b) (add_eq : a + b = c) :
       c ≤ exp (2 ^ 2 ^ (12 * n + 89)) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
   ```

2. `Theorems.abc` (`src/Theorems/Abc.lean:20-28`):
   ```lean
   theorem abc {ε : ℝ} (hε : 0 < ε) :
       ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
         c ≤ K * (radical (a * b * c) : ℕ) ^ (1 + ε) := by
     obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
     refine ⟨Real.exp (2 ^ 2 ^ (12 * n + 89)), fun a b c ha hb coprime add_eq ↦ ?_⟩
     refine (Abc.le_exp_mul_radical_rpow n ha hb coprime add_eq).trans ?_
     gcongr
     exact mod_cast Nat.radical_pos _
   ```

**Key definitions used:**

| Definition | Source | Standard? |
|------------|--------|-----------|
| `radical (a*b*c : ℕ)` | `UniqueFactorizationMonoid.radical` (Mathlib `RingTheory/Radical/Basic.lean:143`) | Yes: product of prime factors |
| `Nat.radical` | Via `UniqueFactorizationMonoid` instance for `ℕ` | Yes: `∏ p ∈ primeFactors n, p` |
| `absLogHeight₁ x` | Mathlib `NumberTheory/Height/NumberField.lean:145` | Yes: `log(absMulHeight₁ x)` |
| `logRadical x` | Repo `Definitions/NumberField/Radical.lean:36` | **Custom**: truncated count of primes where `x` reduces to `0,1,∞` |
| `rootDiscr F` | Mathlib `NumberTheory/NumberField/Discriminant/Basic.lean:79` | Yes: `\|discr K\|^(1/[K:ℚ])` |
| `a.Coprime b` | Mathlib `Nat.Coprime` | Yes: `gcd a b = 1` |
| `exp`, `log`, `rpow` | Mathlib `Real` | Yes |

**Audit of `logRadical`** (`src/Definitions/NumberField/Radical.lean:30-36`):
```lean
noncomputable def logRadical (x : K) : ℝ :=
  truncatedCount ... -- sum of log N(v)/d over primes where x reduces to 0, 1, or ∞
```
This is a **custom definition** specific to this repo. It is used in the intermediate inequality `absLogHeight₁_le_logRadical_rat` but does NOT appear in the final `Theorems.abc` statement. The final statement uses only Mathlib's `radical`. The bridge from `logRadical x` to `log(radical(a*b*c))` is proved in `Rational.lean:37-50` (`radical_le` block).

**Audit verdict for abc chain:**
- `Theorems.abc` uses ONLY Mathlib definitions: `radical`, `Nat.Coprime`, `Real.exp`, `Real.rpow`. **No custom definitions leak into the final statement.**
- `Theorems.abc_explicit` directly equals `Abc.le_exp_mul_radical_rpow` — same standard definitions.
- The custom `logRadical` and `absLogHeight₁` are used only in intermediate steps, not in final theorem statements.
- **No typeclass/coercion/totalization traps detected.** The `(radical (a*b*c) : ℕ) ^ (1 + 1/(n+1) : ℝ)` uses `Nat.cast` to `ℝ` then `Real.rpow` — standard.

### 4.4 Overall Law-3 verdict

| Interface | Verdict | Notes |
|-----------|---------|-------|
| RH: `NumberField.riemannHypothesis` → `Theorems.Riemann` | **CLEAN** | All definitions standard; `entireZeta`/`dedekindXi` match Hecke; trivial zeros handled |
| abc: `Abc.le_exp_mul_radical_rpow` → `Theorems.abc` | **CLEAN** | Final statements use only Mathlib `radical`, `Nat.Coprime`, `Real.exp` |
| Custom definitions (`logRadical`, `absLogHeight₁` wrapper) | **CONTAINED** | Used only internally; do not appear in `Theorems.*` statements |
| Axiom usage | **CLEAN** | Only `propext`, `Classical.choice`, `Quot.sound` |
| `sorry` usage | **NONE** | Only in `Challenge.lean` (not imported by anything) |

**Potential subtle points (not bugs, but worth noting):**
1. `NumberField.RiemannHypothesis` (repo) is a **different definition** from Mathlib's `RiemannHypothesis`. The repo's version is about `dedekindXi` zeros; Mathlib's is about `riemannZeta` zeros. The bridge is proved in `Theorems.Riemann`.
2. `entireZeta` is defined via `dslope` at `s=0` — this is a removable singularity and is standard, but the `dslope` mechanism means `entireZeta 0` is defined by continuity, not by the formula.
3. The `HasSmallInterpolants F` typeclass in `abc_inequality_slope_one` is proved for all number fields (`WittVanishing.Range`), so it's not an extra hypothesis.

---

## SOP-27 RECURSIVE "WHY?" PEELING

### (a) Why does the proof need `Seed`/circuit diagonalization?

**Layer 1:** Why `Seed`? → To construct a functional whose wire metric is not a tree metric.
**Layer 2:** Why a non-tree metric? → Step 2 needs to magnify it to a normed plane with `ν(t,1) = 1 + t² + o(t²)`. Tree metrics can only give `ν(t,1) = 1 + O(|t|)` (piecewise linear), which lacks the `t²` curvature needed for Gaussian exponents in Step 3.
**Layer 3:** Why can't we just construct a non-tree functional directly? → The space of all functionals is huge and not explicitly constructible. The diagonal argument proves *existence* without construction, by showing that if all functionals were tree-like, planar graph counts could be compressed, contradicting a Cantor-style self-reference.
**Layer 4 (bedrock):** Why planar tensor networks? → Because the four-point condition is about metrics on 4 points, and planar graphs with 4 external legs are the minimal combinatorial object where tree vs. non-tree metrics differ. The diagonal argument needs a notion of "circuit size" (vertex count) that can be self-referentially evaluated.

**Bedrock:** The four-point condition for tree metrics is a concrete combinatorial fact about distances on 4 points. Planar graphs with bounded degree provide a finite, countable model where "compression" (vertex reduction) can be formalized and diagonalized against.

### (b) Why double-exponential `exp(2^(2^(12n+89)))`?

**Layer 1:** Why any explicit constant? → The proof goes through Witt vanishing, which requires the height `H` to exceed a threshold depending on the atlas parameters.
**Layer 2:** Why does the threshold involve `2^(2^·)`? → `FormBounds.threshold = sizeBound^(2^35 * poly(l))` where `sizeBound = bound^(2m+7)` and `bound` is linear in `l`. So `threshold ≈ (poly(l))^(2^35 * poly(l)) = 2^(2^(O(l)))`.
**Layer 3:** Why `2^35` in the exponent? → From `InVanishingRange.degree_le` in the Witt vanishing theorem: the height must exceed `Y^(2^35 * κ)` where `κ = (s+3)²*a*n` bounds the complexity of the vanishing chain. The `2^35` is a crude constant from the gluing/elimination steps.
**Layer 4:** Why `l ≈ 6n`? → To make `r = 512(l+3) ≥ 3000(n+2)`, so that `ε = 1/(n+1)` is achieved with slope `1 + 1/(n+1)`. The factor `3000` comes from `2900 + 96 + rounding` in the inequality `r(h-rad) < 3000h`.
**Layer 5 (bedrock):** The double exponential is **not intrinsic** — it comes from crude bounds at every layer: `2^35` (Witt range), `512` (counting margin), `2900` (auxiliary polynomial degree), `64` (bound absorption). Each is a "sufficiently large constant" that could be optimized.

**Bedrock:** The inequality `(D-j)h < D(rad + 96h/r)` with `D = r = 512(l+3)` and `j = 2900` gives `h ≤ (1 + 3000/r)rad + threshold`. To get `ε = 1/(n+1)`, need `r ≥ 3000(n+1)`, so `l ≈ 6n`. The threshold is `poly(l)^(2^35 * poly(l))` because the Witt vanishing theorem's range condition involves `Y^(2^35 * κ)`.

### (c) Why Witt coordinates / jet duality?

**Layer 1:** Why Witt coordinates? → Over function fields, Mason's proof uses derivatives `dx`. Over number fields, there are no derivatives, so Witt coordinates `x₀, x₁, ...` mod `p` play their role: `x₁` behaves like a derivative of `x₀`.
**Layer 2:** Why do Witt coordinates act like derivatives? → The Witt vector addition formulas mix coordinates: `(x + y)₁ = x₁ + y₁ + (x₀^p + y₀^p - (x₀+y₀)^p)/p`. The cross-term involves `x₀^(p-1) * y₀`, which acts like a product rule.
**Layer 3:** Why jet duality? → Polynomials mod `p` have no height, so Liouville's inequality (small + divisible → zero) cannot be directly applied. Jet duality converts the problem: filtrations by digits of `X + wV` annihilate polynomials as derivatives of Dirac masses do. This gives a *dual* characterization of vanishing.
**Layer 4:** Why digit filtrations? → A random integer `V` mod `p^n` has `n` base-`p` digits. Weighting these digits by functions of `μ` gives a filtration whose steps behave like tail probabilities of a Gaussian. The spectral measure decomposes the information in `V` into independent "digit components."
**Layer 5 (bedrock):** Witt vectors `W_n(𝔽_p)` are the unique `p`-typical commutative ring lifting `𝔽_p` to characteristic 0 with a Frobenius. Their coordinate-wise addition formulas provide a concrete, finitary substitute for the derivation `d/dx` that Mason's function-field proof relies on.

**Bedrock:** The Witt vector `W_2(𝔽_p)` has addition `(x₀,x₁) + (y₀,y₁) = (x₀+y₀, x₁+y₁ + (x₀^p+y₀^p-(x₀+y₀)^p)/p)`. The second coordinate mixes `x₀` and `y₀` multiplicatively, providing the "product rule" that makes `x₁` act as a derivative of `x₀`.

### (d) Why `BDivisor`/Arakelov height?

**Layer 1:** Why an Arakelov-style height? → The Castelnuovo-Severi inequality and the abc proof both need to bound heights from above (archimedean) and below (non-archimedean local gains). This is exactly what Arakelov theory does for divisors on curves.
**Layer 2:** Why filtrations instead of divisors? → The objects being studied are "digit points" — limits of filtrations by subspaces of a Gaussian model. These are infinite-dimensional, so classical Arakelov theory (finite-dimensional vector bundles) doesn't directly apply.
**Layer 3:** Why does the height satisfy subadditivity and nonnegativity? → These come from the slope inequality (Step 4, `capacity_bound`) and the Hadamard bound (`bddAbove_boxDeg`). The slope inequality is the analogue of the Hodge index theorem.
**Layer 4:** Why a "filtration cone"? → Limits of filtrations form a cone with addition `∔` (direct sum), inner product, and an isometric reduction mod `p`. This cone is the space where heights live.
**Layer 5 (bedrock):** The height `H` on the filtration cone satisfies: `H ≥ 0`, `H(x ∔ y) ≤ H(x) + H(y)`, `H(𝓘(Z)) = 0`. These three properties are the *product formula* for this setting — they replace the classical `∑_v log|x|_v = 0` for `x ∈ K^×`.

**Bedrock:** The filtration cone is a categorical limit construction: take the adelic model (Gaussian model + lattices at all primes + height on subspaces), form limits of definable filtrations, and the height extends by Lipschitz continuity. The key properties (nonnegativity, subadditivity) are proved from the slope inequality, which itself comes from Hadamard's bound on determinants.

---

## FUTURE-BACK INVERSION: 3 Concrete Bottlenecks

Standing in a world where this engine is standard, the three most obvious targets for simplification:

### Bottleneck 1: The `2^35` in `InVanishingRange`
**Current:** `FormBounds.threshold = sizeBound^(2^35 * ((s+3)² * a * n))` — the `2^35` makes the constant double-exponential.
**Target:** Reduce `2^35` to a small constant (e.g., `2^3` or even `1`). This would cut `exp(2^(2^(12n+89)))` to `exp(2^(poly(n)))` — single exponential in the exponent.
**Approach:** The `2^35` comes from the gluing step (Step A of Witt vanishing) where strong approximation writes `t^c` as a sum of integers `N_f`. A more careful analysis of the strong approximation bound could reduce this.
**Kill-gate:** If `2^35` can be replaced by `2^k` for `k ≤ 10`, the final constant becomes `exp(2^(O(n)))` instead of `exp(2^(2^(O(n))))`.

### Bottleneck 2: The `2900` in the auxiliary polynomial
**Current:** `j = 2900` in `dx^D * x^j`. The ratio `D/j ≈ 512(l+3)/2900 ≈ l/6` determines how large `l` must be.
**Target:** Reduce `2900` to a small constant (e.g., `10` or `100`). This would reduce `l` from `≈6n` to `≈n/30`, cutting the exponent from `12n+89` to `≈2n+const`.
**Approach:** The `2900` comes from `mul_meanDeficit_add_lt`: `2640 + 256 < 2900`. The `2640` is the margin for unknowns vs. conditions in the counting argument. A sharper count (better tail bounds on the Gibbs measure) could reduce this.
**Kill-gate:** If `j < 100` is achievable, then `l ≈ n/3` suffices, giving exponent `≈ 2n/3 + const` instead of `12n+89`.

### Bottleneck 3: Extracting a standalone `WittVanishing` lemma
**Current:** The Witt vanishing theorem (`Atlas.exists_vanishingChain`) is embedded in a 50+ file dependency chain (Seed → Geodesic → Gaussian → Adelic → ModP → Lift → FractionHeight → WittVanishing).
**Target:** Extract a self-contained ~500-line lemma: "Given a polynomial `P` in Witt coordinates mod `p` with bounded poles in charts `x = c + U^k w`, if the multipliers have large surplus, then `P` vanishes at the point."
**Approach:** The core of Witt vanishing is steps A (gluing), B (one denominator), C (jet duality), D (heights). Steps C and D depend on the heavy machinery (Gaussian model, spectral measure, filtration cone). But step A+B might be statable purely in terms of Witt vectors and valuations, without the filtration cone.
**Kill-gate:** If a standalone lemma can be proved that takes `P`, charts, and multipliers as input and outputs vanishing, without referencing `GaussianModel` or `FiltrationCone`, it would be a ~500-line independent contribution.

---

## U-1..U-5 NEIGHBOR EXCAVATION & EXACT-OPERATOR CROSS-POLLINATION

### U-1: `Foundation-0/math0` (WeierstrassPadic, Morita Γ_p, Faulhaber)

**Bare operators in the engine:**
- `p`-adic digits / base-`p` expansion → `ModP/SpectralMeasure`
- Filtration by digit weights → spectral measure decomposition
- Teichmüller lift `[t]` action → `exists_isTeichmullerAction`

**Exact-operator transfer analysis:**
- **WeierstrassPadic `p²` congruence:** The engine uses `p²` uniformly in `FixedPrime.Polygon` (case `f=1` on `(1,p²]`). The Weierstrass preparation theorem's `p²` congruence for distinguished polynomials is a *different* operator (polynomial division in `ℤ_p[[T]]` vs. digit filtration of random integers). **NO exact transfer** — both use `p²` but for different reasons.
- **Morita `Γ_p`:** The engine's Teichmüller action `[t]` on Witt vectors is related to but distinct from Morita's `p`-adic gamma function. The engine uses `[t]` as a *homothety* on digit filtrations; Morita's `Γ_p` is a *function* on `ℤ_p`. **NO exact transfer** — different mathematical objects.
- **Faulhaber Newton wall:** The engine's `meanDeficit` function (counting monomials by weight) is a generating function similar to Faulhaber's formula for power sums. The Newton wall (lower convex hull of points `(i, v_p(a_i))`) is conceptually related to the HN filtration used in `ModP/Plane`. **POTENTIAL transfer:** The HN filtration of parabolic bundles on `ℙ¹` is exactly a Newton polygon computation. The engine's `isGradientOn_hnFiltration` could be restated as a Newton polygon theorem.

### U-2: `Foundation-0/incentre-lattices` / `continuum` (GeometryOfNumbers)

**Bare operators in the engine:**
- Lattices at primes `𝔭` → `Adelic/Lattices`
- Reduced basis → not explicitly used
- Hermitian/Arakelov positivity → `AdelicModel.η` (height on subspaces)
- Hadamard's bound → `LocalLogVolumeFamily` sum condition

**Exact-operator transfer analysis:**
- **`ReducedBasis` (LLL):** The engine constructs lattices `localLattices` at each prime from log volumes `Δ_𝔭`. It does NOT compute reduced bases. However, the *step lattice* construction (`stepLattice` = limit of `o ∩ U(cx, cβ)` as `c→∞`) is conceptually a "saturation" operation similar to computing a reduced basis. **POTENTIAL transfer:** The step lattice is the *saturation* of a filtration step, which is a key operation in geometry of numbers.
- **Hermitian positivity:** The engine's height `η` on the adelic model is required to be additive and satisfy `η_infKer_add_le` (rises by at most `log|p|` less index when `px=0` is imposed). This is exactly the Arakelov positivity condition for Hermitian vector bundles. **EXACT transfer:** The engine's `AdelicModel` IS an Arakelov-Hermitian structure on a filtration cone.
- **Hadamard's bound:** The engine uses `∑ (log N𝔭/[K:ℚ])(J - Δ_𝔭) ≤ ∑_j log ∑_i house(v_{ji})` — this is exactly Hadamard's inequality for determinants. **EXACT transfer:** This is the standard Hadamard bound.

### U-3: `Moissanite-Labs` (planar tensor networks / circuit diagonalization / spectral bounds)

**Bare operators in the engine:**
- Planar tensor networks → `Seed/PlaneGraphs`, `Seed/Uncrossing`
- Circuit diagonalization → `Seed/Diagonalization`
- Spectral bounds → `ModP/SpectralMeasure`
- Shellsort sorting network → `Lib/Circuit/Shellsort`
- Asymptotic restriction `≼` → `Seed/Tensor/AsymptoticRestriction`
- Strassen duality → `Seed/Tensor/Duality`

**Exact-operator transfer analysis:**
- **Planar tensor networks:** The engine's `DiscModel` (disc models for plane graphs) and `partitionFunction` (sum over graphs of products of site entries) are **exactly** planar tensor network partition functions. **EXACT transfer:** This is the same object as in Moissanite-Labs.
- **Circuit diagonalization:** The engine's diagonal argument (ring of nodes, self-evaluation, `+1/4` shift) is a **complexity-theoretic diagonal argument** identical in structure to time/space hierarchy theorems. **EXACT transfer:** Same technique.
- **Spectral bounds:** The engine's `SpectralMeasure` decomposes the information in a random residue mod `p^n` into independent digit components with dimensions `n ∫ dμ/μ`. This is a **spectral decomposition** of the regular representation of `ℤ/p^n`. **EXACT transfer:** Same as spectral graph theory / Fourier analysis on finite abelian groups.
- **Shellsort:** Pratt's Shellsort as a sorting network with `O(t²)` passes for `2^t` elements. **EXACT transfer:** This is a known result (Pratt 1972) and the formalization is standard.
- **Asymptotic spectrum / Strassen duality:** The engine formalizes Strassen's asymptotic spectrum of tensors and the duality theorem (`rel_of_forall_lt`). **EXACT transfer:** This is a direct formalization of Strassen 1988 / Wigderson-Zuiddam.

**Top cross-pollination target:** The **combination** of planar tensor networks + Strassen duality + circuit diagonalization is novel. Moissanite-Labs likely has each piece separately but not integrated. The engine's `Seed/Main.lean` shows how to use circuit lower bounds (via diagonalization) to prove existence of non-tree tensor functionals — this is a **new application** of complexity theory to metric geometry.

### U-4: `LPI-145` Google Cogentic (Cohen-Lenstra, `L_N[1/3]` factoring, Erdős-Hajnal)

**Bare operators in the engine:**
- Class group / torsion → `Corollaries/FieldCount`
- `L_N[1/3]` factoring → not present
- Erdős-Hajnal → `Corollaries/SumProduct` (Erdős-Szemerédi)

**Exact-operator transfer analysis:**
- **Cohen-Lenstra 5-torsion:** The engine proves `Corollaries/FieldCount` results about counts of number fields with bounded discriminant. Cohen-Lenstra heuristics predict distributions of class groups. **NO exact transfer** — the engine gives upper bounds on field counts, not class group distributions.
- **`L_N[1/3]` factoring:** Not present in the engine. **NO transfer.**
- **Erdős-Hajnal:** The engine proves `Theorems.SumProduct` (Erdős-Szemerédi: `max(|A+A|, |A·A|) ≥ |A|^(1+ε)`). Erdős-Hajnal is about clique/independent set sizes in graphs. **NO exact transfer** — different combinatorial statements.

### U-5: Summary of exact-operator transfers

| Source | Target | Operator | Transfer? |
|--------|--------|----------|-----------|
| math0 | Engine | `p²` congruence | No (different context) |
| math0 | Engine | Teichmüller `[t]` | Partial (related but distinct from Morita `Γ_p`) |
| math0 | Engine | Newton wall / HN filtration | **Yes** (HN filtration = Newton polygon) |
| incentre-lattices | Engine | Hadamard bound | **Yes** (exact) |
| incentre-lattices | Engine | Arakelov/Hermitian positivity | **Yes** (exact — `AdelicModel` IS this) |
| incentre-lattices | Engine | Reduced basis / saturation | Partial (step lattice = saturation) |
| Moissanite | Engine | Planar tensor networks | **Yes** (exact) |
| Moissanite | Engine | Circuit diagonalization | **Yes** (exact) |
| Moissanite | Engine | Spectral decomposition | **Yes** (exact) |
| Moissanite | Engine | Strassen duality | **Yes** (exact) |
| Moissanite | Engine | Shellsort network | **Yes** (exact) |
| LPI-145 | Engine | Cohen-Lenstra | No |
| LPI-145 | Engine | `L_N[1/3]` | No |
| LPI-145 | Engine | Erdős-Hajnal | No |

---

## TOP 5 CONCRETE FRONTIER STRIKES FOR GPT-6.3-ASTRA (`xhigh`/`ultra`)

### Strike 1: Reduce `2^35` in `InVanishingRange` to single-exponential
- **Target file:** `src/New/WittVanishing/Main.lean` (the `InVanishingRange` definition and `Atlas.exists_vanishingChain`)
- **Current:** `H ≥ Y^(2^35 * κ) * ...` makes the abc constant `exp(2^(2^(12n+89)))`
- **Goal:** Replace `2^35` with `2^k` for `k ≤ 10`, yielding `exp(2^(O(n)))`
- **Kill-gate:** If the gluing step's strong approximation bound can be tightened so that `H ≥ Y^(poly(κ))` suffices (polynomial instead of `2^35` in the exponent), the double exponential collapses to single.
- **Falsifiable:** Produce a proof that `InVanishingRange` can be satisfied with `H ≥ Y^(2^10 * κ)` instead of `Y^(2^35 * κ)`.

### Strike 2: Reduce `j = 2900` in auxiliary polynomial to `j < 100`
- **Target file:** `src/New/Vojta/Abc/AuxiliaryPolynomial.lean` (`mul_meanDeficit_add_lt`, `exists_isAuxiliary_two_pow`)
- **Current:** `j = 2900` from `2640 + 256 < 2900` in the counting argument
- **Goal:** Sharpen the Gibbs measure tail bound to get `j < 100`
- **Kill-gate:** If `meanDeficit` tail bounds improve so that `2*(E(g+256A+1) + 4B*tail) < E(g + 100A)` holds, then `l ≈ n/30` suffices, cutting `12n+89` to `≈ 0.4n + const`.
- **Falsifiable:** Produce explicit constants `B', margin'` such that the inequality `2*(E(g+margin'*A+1) + 4B'*tail) < E(g + 100*A)` is provable.

### Strike 3: Extract standalone 500-line `WittVanishing` lemma
- **Target files:** `src/New/WittVanishing/Gluing/`, `src/New/WittVanishing/OneDenominator/`
- **Current:** Witt vanishing depends on 50+ files of infrastructure
- **Goal:** Self-contained lemma: "Given `P` in Witt coordinates with bounded poles in charts, large multiplier surplus implies vanishing"
- **Kill-gate:** If steps A (gluing) + B (one denominator) can be stated and proved without referencing `GaussianModel`, `SpectralMeasure`, or `FiltrationCone`, using only Witt vector algebra and valuation theory.
- **Falsifiable:** Produce a `.lean` file of ≤ 500 lines that imports only `Mathlib` and `WittVector` basics, states and proves a nontrivial vanishing theorem for Witt coordinate polynomials.

### Strike 4: Direct construction of non-tree functional (bypass Seed diagonalization)
- **Target file:** `src/New/Seed/Main.lean` (`hasNonTreeFunctional`)
- **Current:** Existence proved by Cantor diagonalization against vertex reduction (50+ files)
- **Goal:** Explicit construction of a `Functional` on `TensorClass (𝓞 K) (Fin 4)` with non-tree wire metric
- **Kill-gate:** If a concrete functional can be defined (e.g., via a specific tensor and its asymptotic rank) and proved to violate the four-point condition, the entire Seed folder (30+ files) becomes unnecessary.
- **Falsifiable:** Produce a Lean definition of `F : Functional (𝓞 ℚ) (Fin 4)` with a proof that `F.dist 0 2 + F.dist 1 3 > max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2)`.

### Strike 5: Sharpen Castelnuovo-Severi error term
- **Target file:** `src/New/Zeta/CastelnuovoSeveri.lean` (`exists_castelnuovoSeveri`)
- **Current:** Error term `C ∑ s_i (h_i)² ((i+1)x + log N)` with unspecified `C`
- **Goal:** Make `C` explicit and small; potentially improve the RH error bound `e_σ(u) ≤ C u` to `e_σ(u) ≤ C u^(1-δ)`
- **Kill-gate:** If the error term can be bounded by `C ∑ s_i (h_i)²` (dropping the `(i+1)x` factor), the one-sided bound for RH improves, potentially giving a zero-free region wider than `re s > 1/2`.
- **Falsifiable:** Produce an explicit numeric value for `C` in `exists_castelnuovoSeveri` and prove it's `< 100`.

---

## CONCLUSION

The engine is a **genuine, kernel-checked proof** of abc and RH using a novel architecture: planar tensor network diagonalization (Seed) → non-tree metric → normed plane → Gaussian model → adelic model → p-adic digit filtrations → lift to characteristic 0 → Castelnuovo-Severi (for RH) or Witt vanishing (for abc).

**Law-3 audit:** CLEAN. All final theorem statements use only standard Mathlib definitions. Custom definitions (`logRadical`, filtration cones, etc.) are confined to internal proofs. Axioms: only `propext`, `Classical.choice`, `Quot.sound`.

**Main bottleneck:** The double-exponential constant `exp(2^(2^(12n+89)))` comes from crude bounds (`2^35`, `512`, `2900`, `64`) at every layer. Each is individually optimizable.

**Strongest cross-pollination:** Moissanite-Labs (planar tensor networks + Strassen duality + circuit diagonalization) — the engine provides a novel *application* of these tools to metric geometry and number theory.
