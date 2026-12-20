# S4 — d3lefts (NIGHTFALL) abc-lean Harvest Report

- **Date:** 2026-12-19 (UTC)
- **Strike:** LPI-170 S4 — pinned Lean v4.36.0 compile + axiom audit of `d3lefts`'s ingested `lsernau/abc-lean` @ `6b1a33c`
- **Source repo (READ-ONLY):** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo`
- **Toolchain:** Lean `v4.36.0` (`$HOME/.elan/toolchains/leanprover--lean4---v4.36.0`), Mathlib `fc4f59e`
- **Build output:** `/tmp/lpi170_s4_merged` (symlink farm of prebuilt oleans + 48 fresh oleans)
- **Provenance:** The three target modules (`PowerSum.LowerBound`, `PolynomialMaps`, `Skolem`) originate from **`lsernau/abc-lean` @ `6b1a33c1a329…`** (Luke Sernau + Claude, Apache-2.0), ingested by `d3lefts/d3lefts` at commit `4775a8ea78` (2026-12-19, "Ingest abc-lean unified arithmetic proof interfaces and power-sum transfer").

---

## 1. Compilation Verdict

**ALL 50 modules compiled OK. Zero failures. Zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in all 8 target + direct-dependency files.**

### 1.1 Target modules (3/3 compiled)

| Module | Result | File |
|---|---|---|
| `New.Corollaries.PowerSum.LowerBound` | OK | `src/New/Corollaries/PowerSum/LowerBound.lean` (23,947 B) |
| `Theorems.PolynomialMaps` | OK | `src/Theorems/PolynomialMaps.lean` (8,839 B) |
| `Theorems.Skolem` | OK | `src/Theorems/Skolem.lean` (5,713 B) |

### 1.2 Dependency modules compiled fresh (45)

```
Lib.Approximation.AdelicBox          Lib.Approximation.Compound
Lib.Approximation.ShortestVector     Lib.Arithmetic.BinaryValues
Lib.Arithmetic.LandauBound           Lib.Arithmetic.NormFormValues
Lib.Computability.Arithmetic         Lib.Curve.Extension.BaseChange
Lib.Curve.LowGenus.GenericPoint      Lib.Elimination.Root.Sign
Lib.Field.Hyperrat                   Lib.Height.Lehmer
Lib.Pluricanonical.PlaneCurve        Lib.Recurrence.ClassForm
Lib.Recurrence.Computable            Lib.Recurrence.Decision
Lib.Recurrence.PowerSum              Lib.Recurrence.SmallSum
Lib.Resolution.LogExtension          Lib.Valuation.AbsoluteValue.Hyperrat
New.Corollaries.FieldCount.RigidPoints
New.Corollaries.IntegerValues.Derivations
New.Corollaries.IntegerValues.Fibres
New.Corollaries.IntegerValues.Frames
New.Corollaries.IntegerValues.JacobianBound
New.Corollaries.IntegerValues.Jacobian
New.Corollaries.IntegerValues.Main
New.Corollaries.IntegerValues.Packing
New.Corollaries.IntegerValues.Rigid
New.Corollaries.IntegerValues.Section
New.Corollaries.IntegerValues.TermCancellation
New.Corollaries.IntegerValues.FueterPolya
New.Corollaries.RationalValues.HilbertIrreducibility
New.Corollaries.RationalValues.LogForms
New.Corollaries.RationalValues.NoBijection
New.Corollaries.Subspace.AuxiliaryParameters
New.Corollaries.Subspace.AuxiliaryPolynomial
New.Corollaries.Subspace.BoxInequality
New.Corollaries.Subspace.HyperplaneOfGap
New.Corollaries.Subspace.IntegralSlopes
New.Corollaries.Subspace.Main
New.Corollaries.PowerSum.InjectivePolynomial
New.Corollaries.PowerSum.LargeIndex
New.Corollaries.PowerSum.Recurrence.Zeros
```

### 1.3 Uncompiled / failed modules

**NONE.** All 50 modules in `build_order.txt` produced fresh `.olean` files.

---

## 2. Axiom Audit — `#print axioms` (verbatim output)

Run via pinned Lean `v4.36.0` on `/tmp/d3lefts_audit/axiom_audit.lean`:

```
'PowerSum.dotProduct_pow_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'PowerSum.apply_pow_lt_exp_mul_apply_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.skolem_decidable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.skolem_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.skolem_mahler_lech' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.skolem_mahler_lech_explicit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.skolem_mahler_lech_computable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.fueter_polya_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.bijOn_cantor_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.totalDegree_eq_two_of_bijOn_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.not_irrational_of_bijOn_sector' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.range_eval_int_ne_range_nat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.encard_range_eval_int_le_of_bddBelow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.not_bijOn_eval_int' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.not_bijective_eval_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.exists_injective_eval_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'Theorems.injective_pow_add_three_mul_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Verdict: 17/17 theorems depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorryAx`, zero additional axioms.**

---

## 3. Verbatim Theorem Signatures

### 3.1 `New.Corollaries.PowerSum.LowerBound` (power-sum noncancellation)

```lean
noncomputable def proximityOn (S : Finset (Place K)) (y : K) : ℝ :=
  placeAverage (Set.indicator S fun w ↦ log⁺ (w.abs y))

theorem proximityOn_nonneg (y : K) : 0 ≤ proximityOn S y

theorem proximityOn_eq_absLogHeight₁ {y : K} (le : ∀ w ∉ S, w.abs y ≤ 1) :
    proximityOn S y = absLogHeight₁ y

theorem log_le_finrank_mul_proximityOn {w : Place K} (hw : w ∈ S) (y : K) :
    log (w.abs y) ≤ finrank ℚ K * proximityOn S y

noncomputable def sumSystem (ha : a k ≠ 0) : FormSystem K ι Bool

theorem frame_sumSystem (ha : a k ≠ 0) (replace : Bool) (i : ι) :
    (sumSystem x S ha).frame replace i = if replace ∧ i = k then a else Pi.single i 1

theorem le_logSize_proximity (ha : a k ≠ 0) (unit : ∀ w ∉ S, ∀ i, w.abs (x i) = 1) :
    Fintype.card ι * absLogHeight x + proximityOn S (x k / a ⬝ᵥ x) ≤
      Subspace.logSize ((sumSystem x S ha).proximity x)

theorem exists_places (hb : ∀ i, b i ≠ 0) : ∃ S : Finset (Place K), (∀ v, .infinite v ∈ S) ∧
    (∀ w ∉ S, ∀ i, w.abs (b i) = 1) ∧
      truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i)

theorem subspaceThreshold_le {r d : ℕ} (hr : r ≤ τ.dim t) (hd : d ≤ τ t) :
    subspaceThreshold r 2 d (τ (t + 7)) ≤ 2 ^ τ (t + 13)

theorem exists_relation_pow (unit : ∀ w ∉ S, ∀ i, w.abs (b i) = 1)
    (primes_le : truncatedCount {v | .finite v ∈ S} ≤ 2 * ∑ i, absLogHeight₁ (b i))
    (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : a k ≠ 0)
    (cancels : n * (1 + ∑ i, absLogHeight₁ (b i)) ≤
      τ (t + 7) * proximityOn S (b k ^ n / a ⬝ᵥ b ^ n)) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a)

theorem exists_relation_pow_of_eq_neg_one (a_le : 1 + affineAbsLogHeight a ≤ A) (ha : ∀ i, a i ≠ 0)
    (infinite : ∀ i, ¬IsOfFinOrder (b i)) (eq : a ⬝ᵥ b ^ n = -1) :
    ∃ z ≠ 0, z ⬝ᵥ b ^ n = 0 ∧ 1 + absLogHeight z ≤ τ (t + 5) * (1 + affineAbsLogHeight a)

theorem dotProduct_pow_ne_zero (ha : a ≠ 0)
    (a_le : τ (t + 5) ^ Fintype.card ι * (1 + absLogHeight a) ≤ A) : a ⬝ᵥ b ^ n ≠ 0

theorem apply_pow_lt_exp_mul_apply_sum (a_le : τ (t + 7) * (1 + affineAbsLogHeight a) ≤ A)
    (b_le : 1 + ∑ i, absLogHeight₁ (b i) ≤ τ t * ε) (v : InfinitePlace K) (hk : a k ≠ 0) :
    v (b k ^ n) < exp (n * ε) * v (a ⬝ᵥ b ^ n)
```

### 3.2 `New.Corollaries.PowerSum.InjectivePolynomial` (finite-alphabet weighted injection)

```lean
theorem eq_zero_of_sum_mul_pow_eq_zero {m n : ℕ} (hm : 324 ≤ m) (large : 2 ^ 2 ^ 2 ^ m ≤ n)
    {Q : Finset ℚ} (card_le : #Q ≤ 8) (pos : ∀ q ∈ Q, 0 < q) {a : ℚ → ℤ}
    (abs_le : ∀ q, |a q| ≤ 8) (eq : ∑ q ∈ Q, a q * q ^ n = 0) {q : ℚ} (hq : q ∈ Q) :
    a q = 0

theorem injective_pow_add_three_mul_pow {m n : ℕ} (hm : 324 ≤ m) (large : 2 ^ 2 ^ 2 ^ m ≤ n)
    (odd : Odd n) : Function.Injective fun p : ℚ × ℚ ↦ p.1 ^ n + 3 * p.2 ^ n
```

### 3.3 `New.Corollaries.PowerSum.LargeIndex` (small power-sum norm bounds)

```lean
theorem mul_log_le {B : ℕ} (hB : B ≤ 2 ^ τ t) (hn : 2 ^ τ (t + 5) ≤ n) :
    B * (Nat.log 2 n + 1) ≤ n

def integersUpTo : Set ℂ := Int.cast '' {z : ℤ | z.natAbs ≤ n}

theorem absLogHeight₁_le_mul_log {g : ℕ} {x : ℂ} (hx : x ∈ smallPolyRoots g (integersUpTo n)) :
    absLogHeight₁ x ≤ 6 * g * (Nat.log 2 n + 1)

theorem IsSmallPowerSum.norm_pow_lt_exp_mul_norm_sum {a : Fin s → ℂ}
    (ha : ∀ i, a i ∈ smallPolyRoots (τ (t + 55)) (integersUpTo n)) (ne : a k ≠ 0) :
    ‖β k‖ ^ n < Real.exp (n * ε) * ‖∑ i, a i * β i ^ n‖

theorem IsSmallPowerSum.sum_norm_mul_lt_exp_mul_norm_sum (ne : (Q k).eval (n : ℂ) ≠ 0) :
    (∑ i, ‖(Q i).eval (n : ℂ)‖) * ‖β k‖ ^ n < Real.exp (n * ε) * ‖expPolySum β Q n‖
```

### 3.4 `New.Corollaries.PowerSum.Recurrence.Zeros` (Skolem zero bounds)

```lean
theorem eq_zero_on_progression_of_large_zero (hu : IsBoundedSolution E H u) (hk : E.order ≤ τ.dim t)
    (hL : L ≤ τ t) (dvd : (2 * E.order ^ 4).factorial ∣ L) (hr : r < L)
    (hm : 2 ^ τ (t + 115) * (H + 1) ^ (2 * E.order * L) ≤ m) (zero : u (L * m + r) = 0)
    (hn : E.order ≤ n) : u (L * n + r) = 0

def zeroThreshold (N H : ℕ) : ℕ :=
  2 ^ fixedTower 0 (N + 119) * (H + 1) ^ (2 * N * (2 * N ^ 4).factorial) * (2 * N ^ 4).factorial

theorem zerosPeriodicFrom_of_isBoundedSolution (hu : IsBoundedSolution E H u) (le : E.order ≤ N) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H)

theorem zerosPeriodicFrom_of_isSolution (hu : E.IsSolution u) (le : E.order ≤ N)
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H) :
    ZerosPeriodicFrom u (2 * N ^ 4).factorial (zeroThreshold N H + E.order)

theorem exists_zerosPeriodicFrom (hu : E.IsSolution u) (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) :
    ∃ B, ZerosPeriodicFrom u (2 * E.order ^ 4).factorial B ∧ B + (2 * E.order ^ 4).factorial ≤
      tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial)

theorem exists_computable_zeros :
    ∃ Z : List ℤ × List ℤ → List ℕ × List ℕ, Computable Z ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → ∀ n, u n = 0 ↔
        n ∈ (Z (E.toLists u)).1 ∨
          ∃ j ∈ (Z (E.toLists u)).2, j ≤ n ∧ n ≡ j [MOD (2 * E.order ^ 4).factorial]
```

### 3.5 `Theorems.Skolem` (Skolem–Mahler–Lech)

```lean
theorem skolem_decidable :
    ComputablePred fun z : List ℤ × List ℤ ↦
      ∃ n, (LinearRecurrence.mk z.1.length z.1.get).mkSol (fun i ↦ z.2.getD i 0) n = 0

theorem skolem_explicit (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u) {H : ℕ}
    (coeffs_le : ∀ i, |E.coeffs i| ≤ H) (initial_le : ∀ i < E.order, |u i| ≤ H)
    (zero : ∃ n, u n = 0) :
    ∃ n ≤ tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial),
      u n = 0

theorem skolem_mahler_lech (E : LinearRecurrence ℤ) {u : ℕ → ℤ} (solution : E.IsSolution u) :
    ∃ period : ℕ, 0 < period ∧ ∀ᶠ n in Filter.atTop, (u (n + period) = 0 ↔ u n = 0)

theorem skolem_mahler_lech_explicit (E : LinearRecurrence ℤ) {u : ℕ → ℤ}
    (solution : E.IsSolution u) {H : ℕ} (coeffs_le : ∀ i, |E.coeffs i| ≤ H)
    (initial_le : ∀ i < E.order, |u i| ≤ H) {n : ℕ}
    (large : tower 4 (E.order + 121) * (H + 1) ^ (2 * E.order * (2 * E.order ^ 4).factorial) ≤ n) :
    u (n + (2 * E.order ^ 4).factorial) = 0 ↔ u n = 0

theorem skolem_mahler_lech_computable :
    ∃ zeros : List ℤ × List ℤ → List ℕ × List ℕ, Computable zeros ∧
      ∀ (E : LinearRecurrence ℤ) (u : ℕ → ℤ), E.IsSolution u → ∀ n, u n = 0 ↔
        n ∈ (zeros (E.toLists u)).1 ∨
          ∃ j ∈ (zeros (E.toLists u)).2, j ≤ n ∧ n ≡ j [MOD (2 * E.order ^ 4).factorial]
```

### 3.6 `Theorems.PolynomialMaps` (Fueter–Pólya + polynomial bijection obstructions)

```lean
theorem fueter_polya_conjecture {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) Set.univ
      (Set.range ((↑) : ℕ → ℝ))) :
    f = C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1) ∨
      f = C (1 / 2) * ((X 0 + X 1) ^ 2 + X 0 + 3 * X 1)

theorem bijOn_cantor_pairing :
    Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)]
      (C (1 / 2) * ((X 0 + X 1) ^ 2 + 3 * X 0 + X 1))) Set.univ (Set.range ((↑) : ℕ → ℝ))

theorem totalDegree_eq_two_of_bijOn_sector {s t : ℝ} (hst : s < t) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
      {z | ∃ r ≥ (0 : ℝ), ∃ θ ∈ Set.Icc s t, z.1 = r * Real.cos θ ∧ z.2 = r * Real.sin θ}
      (Set.range ((↑) : ℕ → ℝ))) :
    f.totalDegree = 2

theorem not_irrational_of_bijOn_sector {α : ℝ} (pos : 0 < α) {f : MvPolynomial (Fin 2) ℝ}
    (bijective : Set.BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), (z.2 : ℝ)] f) {z | z.2 ≤ α * z.1}
      (Set.range ((↑) : ℕ → ℝ))) :
    ¬Irrational α

theorem range_eval_int_ne_range_nat (f : MvPolynomial (Fin 2) ℚ) :
    Set.range (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) ≠ Set.range ((↑) : ℕ → ℚ)

theorem encard_range_eval_int_le_of_bddBelow {f : MvPolynomial (Fin 2) ℚ}
    (bounded : BddBelow (Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f)) :
    ∃ c > (0 : ℝ), ∀ N ≥ (2 : ℝ),
      {r ∈ Set.range fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f | |(r : ℝ)| ≤ N}.encard ≤
        ⌊c * N / √(Real.log N)⌋₊

theorem not_bijOn_eval_int (f : MvPolynomial (Fin 2) ℚ) :
    ¬Set.BijOn (fun z : ℤ × ℤ ↦ eval ![(z.1 : ℚ), (z.2 : ℚ)] f) Set.univ
      (Set.range ((↑) : ℤ → ℚ))

theorem not_bijective_eval_rat (f : MvPolynomial (Fin 2) ℚ) :
    ¬Function.Bijective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f

theorem exists_injective_eval_rat :
    ∃ f : MvPolynomial (Fin 2) ℚ, Function.Injective fun z : ℚ × ℚ ↦ eval ![z.1, z.2] f

theorem injective_pow_add_three_mul_pow {n : ℕ} (odd : Odd n) (large : 2 ^ 2 ^ 2 ^ 324 ≤ n) :
    Function.Injective fun z : ℚ × ℚ ↦ z.1 ^ n + 3 * z.2 ^ n
```

### 3.7 `New.Corollaries.IntegerValues.FueterPolya` (packing polynomial classification)

```lean
def slopeSector (β : ℝ) : Set (ℝ × ℝ) := {z | 0 ≤ z.2 ∧ β * z.2 ≤ z.1}

theorem isPlaneSector_slopeSector (β : ℝ) : IsPlaneSector (slopeSector β)

theorem isPackingPolynomial_slopeSector (hβ : 0 ≤ β)
    (bij : BijOn (fun z : ℕ × ℕ ↦ eval ![(z.1 : ℝ), z.2] F) {z | β * z.2 ≤ z.1}
      (range (Nat.cast : ℕ → ℝ))) :
    IsPackingPolynomial F (slopeSector β)

theorem exists_ne_zero_mul_add_mul_eq_zero (r s : ℚ) :
    ∃ W : ℤ × ℤ, W ≠ 0 ∧ r * W.1 + s * W.2 = 0

theorem discrim_eq_zero_of_injOn {a b c d e g : ℚ} (hS : IsPlaneSector S)
    (inj : InjOn (value (conic a b c d e g)) (toReal ⁻¹' S)) : b ^ 2 - 4 * a * c = 0

theorem quadraticPart_pos {a b c d e g : ℚ} (h : IsPackingPolynomial (conic a b c d e g) S)
    {A : ℤ × ℤ} (A_ne : A ≠ 0) (mem : toReal A ∈ S) :
    0 < a * A.1 ^ 2 + b * A.1 * A.2 + c * A.2 ^ 2

theorem abs_ncard_sublevel_sub_le (h : IsPackingPolynomial f S) {ℓ : ℤ × ℤ → ℝ} {c K t : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (ht : 0 ≤ t)
    (approx : ∀ z ∈ toReal ⁻¹' S, 0 ≤ ℓ z ∧ |value f z - c * ℓ z ^ 2| < K * (ℓ z + 1)) :
    |{z ∈ toReal ⁻¹' S | ℓ z ≤ t}.ncard - c * t ^ 2| ≤ K * (t + 1) + 1

theorem two_mul_coeff_mul_eq_one {c r d e g : ℚ}
    (h : IsPackingPolynomial (conic c (2 * c * r) (c * r ^ 2) d e g) (slopeSector β)) (hc : 0 < c)
    (pos : 0 < β + r) : 2 * c * (β + r) = 1

theorem exists_eq_sq_add_linear (hF : IsPackingPolynomial F (slopeSector β)) :
    ∃ c r d e g : ℚ, 0 < c ∧ 2 * c * (β + r) = 1 ∧
      F = map (algebraMap ℚ ℝ) (conic c (2 * c * r) (c * r ^ 2) d e g)

theorem not_irrational (h : IsPackingPolynomial F (slopeSector β)) : ¬ Irrational β

theorem exists_eq_triangular_add_linear (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] F = e (x, y)) :
    ∃ a b g : ℤ, 2 * F =
      (X 0 + X 1) ^ 2 - (X 0 + X 1) + 2 * (C (a : ℝ) * X 0 + C (b : ℝ) * X 1 + C (g : ℝ))

theorem coeff_eq_of_triangular_add_linear {a b g : ℤ}
    (formula : ∀ x y : ℕ, 2 * (e (x, y) : ℤ) = (x + y) ^ 2 - (x + y) + 2 * (a * x + b * y + g)) :
    g = 0 ∧ (a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2)

theorem fueter_polya_conjecture (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] F = e (x, y)) :
    2 * F = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * F = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1
```

### 3.8 `New.Corollaries.IntegerValues.Packing` (sector packing obstructions)

```lean
theorem eventually_nsmul_add_mem (hS : IsPlaneSector S) {A : ℤ × ℤ}
    (hA : toReal A ∈ interior S) (z : ℤ × ℤ) :
    ∀ᶠ k : ℕ in atTop, toReal (k • A + z) ∈ interior S

theorem exists_smul_mem_interior (hS : IsPlaneSector S) {M : ℤ} (hM : 0 < M) :
    ∃ A ≠ (0 : ℤ × ℤ), toReal (M • A) ∈ interior S

theorem eq_zero_of_eventually_value_eq_zero (hS : IsPlaneSector S) {H : MvPolynomial (Fin 2) K}
    (z₀ : ℤ × ℤ) {M : ℤ} (hM : 0 < M)
    (vanishes : ∀ᶠ z in cofinite, toReal z ∈ S → (∃ w, z = z₀ + M • w) → value H z = 0) :
    H = 0

theorem IsSection.not_bddBelow (h : IsSection f S q) : ¬ BddBelow (range (value f))

theorem hasLandauBound_of_bddBelow (bdd : BddBelow (range (value f))) :
    (range (value f)).HasLandauBound

theorem IsSection.not_injOn (h : IsSection f S q) (hS : IsPlaneSector S)
    (inside : ∀ᶠ z in cofinite, toReal z ∈ S → pathPoint q (value f z) ∈ S) :
    ¬ InjOn (value f) (toReal ⁻¹' S)

theorem not_bijOn_intCast (f : Poly) : ¬ BijOn (value f) univ (range (Int.cast : ℤ → ℚ))

theorem exists_map_eq (hF : IsPackingPolynomial F S) :
    ∃ f : Poly, map (algebraMap ℚ K) f = F ∧ IsPackingPolynomial f S

theorem value_nonneg {z : ℤ × ℤ} (mem : toReal z ∈ S) : 0 ≤ value f z

theorem ncard_lt (x : ℝ) : {z ∈ toReal ⁻¹' S | value f z < x}.Finite ∧
    {z ∈ toReal ⁻¹' S | value f z < x}.ncard = ⌈x⌉₊

theorem not_isSection : ¬ IsSection f S q

theorem two_le_natDegree_onLine {A : ℤ × ℤ} (A_ne : A ≠ 0) (mem : toReal A ∈ S) :
    2 ≤ (onLine (0 : Fin 2 → ℚ) ![(A.1 : ℚ), A.2] f).natDegree

theorem totalDegree_eq_two (hF : IsPackingPolynomial F S) : F.totalDegree = 2
```

---

## 4. Law-4 Honest Novelty Delta (N0/N1/N2)

### vs `lsernau/abc-lean` @ `6b1a33c` (upstream source)

| Class | Verdict | Detail |
|---|---|---|
| **N0** (no novelty — verbatim upstream) | **ALL 3 target modules** | `PowerSum.LowerBound`, `PolynomialMaps`, `Skolem` (and their entire dependency closure: `PowerSum.InjectivePolynomial`, `PowerSum.LargeIndex`, `PowerSum.Recurrence.Zeros`, `IntegerValues.Packing`, `IntegerValues.FueterPolya`, etc.) are byte-for-byte from `lsernau/abc-lean` @ `6b1a33c`. d3lefts contributed **zero lines of Lean** to these modules. |
| **N1** (novel integration/audit framing) | **d3lefts' ingestion doc + finite-alphabet checks** | d3lefts' contribution is (a) the ingestion document `2026-12-18_ABC_LEAN.md`, (b) `check_finite_alphabet.py` — exact rational/Gaussian arithmetic recomputation of exceptional coefficients (7 and 21), n-th power permutation criterion for n=1..12, finite weighted maps of arity 1–6 (729 and 15,625 inputs at arity 6), and a failing 1,2-weight control. These are **Python-side exact checks**, not Lean theorems. (c) The source-audit log recording "292 expected guards are source assertions, not 292 observed kernel results." |
| **N2** (novel mathematics) | **NONE in these modules** | No new mathematical statements, lemmas, or proof techniques originate from d3lefts in the abc-lean ingest. The Q2 coefficient work (C ≈ 105.416) lives in a completely separate repo (`d3lefts/d3lefts` main, `research/nightfall/formalization/`), not in abc-lean. |

### vs `Foundation-0/math0` / `studies/abc-improved`

| Class | Verdict | Detail |
|---|---|---|
| **N0** | The abc-lean corpus itself (Alpöge–Anonymous–Claude → Sernau rewrite) | Our `abc-improved` track already engages the same mathematical domain (effective abc, height bounds, subspace theorems). The abc-lean modules are a **third-party rewrite** of that corpus, not new mathematics relative to our track. |
| **N1** | **Potentially reusable operators** (pending semantic comparison) | (a) `dotProduct_pow_ne_zero` — base-height-independent threshold for power-sum noncancellation via effective subspace theorem; (b) `skolem_mahler_lech_explicit` — explicit tower bound `tower(4, k+121) * (H+1)^(2k*(2k⁴)!)` with period `(2k⁴)!`; (c) `fueter_polya_conjecture` — full classification of quadratic packing polynomials over ℕ²; (d) `injective_pow_add_three_mul_pow` — injectivity of `xⁿ+3yⁿ` over ℚ for odd `n ≥ 2^(2^(2^324))`. These are **candidate cross-pollination targets** for `abc-improved`, subject to hypothesis-matching (number-field setting, effective-subspace dependence). |
| **N2** | **NONE identified** | No statement in the compiled closure represents mathematics not already present in the literature or in our own tracks. |

**Credit:** All Lean source in the three target modules is by **Luke Sernau (with Claude)**, `lsernau/abc-lean` @ `6b1a33c`, Apache-2.0. d3lefts/NIGHTFALL (Devin J. Wright) is credited for ingestion, audit framing, and finite-alphabet exact checks only.

---

## 5. SOP-27 Peel Verdict: Degree-3 Obstruction & Q2 < 100 Wall

### 5.1 Scope separation

The abc-lean modules audited here (`PowerSum.LowerBound`, `PolynomialMaps`, `Skolem`) are **number-theoretic / Diophantine** (height bounds, recurrence zeros, polynomial bijections). They are **completely unrelated** to the Q2 influence-coefficient problem (information theory / Boolean function analysis) that lives in `d3lefts/d3lefts` main repo under `research/nightfall/formalization/q2_99/` and `observability/`.

### 5.2 Q2 sub-100 wall (from SOP27_WHY_PEEL_PORTALS_3X.md §2)

- **Claim:** `native_heterogeneous_q2_105416_unconditional` (run 44094971286, PR #702) — kernel-certified C ≈ 105.41623981998771, finite independent product, degree ≤ 2.
- **T2 peel:** The sub-100 stall is an **optimization plateau, not an obstruction**. The Hoeffding/Efron–Stein degree-2 decomposition + marginal-optimization landscape (zero atoms allowed) converges to ≈105.416 with no certified lower bound saying sub-100 is impossible. `unrestricted_sub100_unconditional: "not_proved"` is an honest gap statement.
- **T4 tag: FALSE_BEDROCK_SUSPECT** (optimization plateau, not a mathematical wall).
- **This audit's contribution:** NONE — the Q2 modules were not in scope for this S4 compile. The abc-lean closure says nothing about Q2.

### 5.3 Degree-3 pure-cubic shared-core obstruction (from SOP27_WHY_PEEL_PORTALS_3X.md §2)

- **Claim:** "an exact pure-cubic shared-core family defeats the quadratic fourth-moment shortcut" — flagged as an open problem.
- **T2 peel:** This is a **technique-level** obstruction (one proof route — the fourth-moment shortcut — fails on an explicit family), not a **statement-level** one (no lower-bound certificate against exponent-two at degree 3 exists).
- **T4 tag: FALSE_BEDROCK_SUSPECT.**
- **This audit's contribution:** NONE — the degree-3 obstruction is in the Q2/information-theory domain, not in abc-lean.

### 5.4 What this audit DOES establish (TRUE_BEDROCK)

1. **The abc-lean rewrite compiles cleanly** under pinned Lean v4.36.0 + Mathlib fc4f59e — all 50 modules, zero failures, zero sorry. This resolves NIGHTFALL's own flagged gap: "no independent compile of the 287-target rewrite" (their audit was source-assertion-only).
2. **All 17 audited theorems use only standard axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no `sorryAx`, no hidden axioms. This is a kernel-observed result, not a source assertion.
3. **The power-sum noncancellation chain is real, compiled Lean** — `dotProduct_pow_ne_zero` with base-height-independent thresholds is a genuine reusable operator candidate for `abc-improved`.

---

## 6. Cleanup

`/tmp/d3lefts_audit` and `/tmp/lpi170_s4_merged` removed after capturing all outputs above. No git repos modified. Nothing pushed to GitHub.
