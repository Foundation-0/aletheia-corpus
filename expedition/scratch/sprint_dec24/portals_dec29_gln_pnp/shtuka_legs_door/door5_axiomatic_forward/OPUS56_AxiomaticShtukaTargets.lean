import Mathlib

/-!
# LPI-425 Lean 4 targets: forward theory from `ShtukaCondition` taken as an axiom

Definitions in section `Verbatim` are copied character-for-character from
`constantterm/gln@9924a35 : Results/Clauses/Shtukas/Defs.lean` (lines 13-68, 102-103, 221-235),
restricted to what the statements below need.

Status of each declaration:
* `upperTriangular_no_frobenius_form`   PROVED (no `sorry`).
* `shtukaCondition_iff_chain`, `independent_of_dense_subgroup`, `no_legs_trivial`,
  `rk_formula`                           STATED ONLY (`sorry`); proofs are in the markdown, Ch. 4.
-/

noncomputable section
open scoped NNReal

namespace LPI425

section Verbatim

abbrev Forms (K : Type*) [Field K] (n : ℕ) := Module.Dual K (Fin n → K)

structure JetFiltration (K : Type*) [Field K] [CharZero K] (n : ℕ) where
  W : ℕ → Submodule K (Forms K n)
  antitone : Antitone W
  W_zero : W 0 = ⊤
  eventually_bot : ∃ N, ∀ j, N ≤ j → W j = ⊥

namespace JetFiltration

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

def steps (U : Submodule K (Forms K n)) : ℕ → Submodule K (Forms K n)
  | 0 => ⊤
  | 1 => U
  | _ + 2 => ⊥

def ofSubspace (U : Submodule K (Forms K n)) : JetFiltration K n where
  W := steps U
  antitone := antitone_nat_of_succ_le fun j =>
    match j with
    | 0 => le_top
    | 1 => bot_le
    | _ + 2 => bot_le
  W_zero := rfl
  eventually_bot := ⟨2, fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rfl⟩

instance instZero : Zero (JetFiltration K n) := ⟨ofSubspace ⊥⟩

def c (A : JetFiltration K n) : ℕ := ∑ᶠ j : ℕ, Module.finrank K (A.W (j + 1))

def d (A B : JetFiltration K n) (i j : ℕ) : ℕ :=
  Module.finrank K (A.W i ⊓ B.W j : Submodule K (Forms K n))

def m (A B : JetFiltration K n) (i j : ℕ) : ℤ :=
  (d A B i j : ℤ) - d A B (i + 1) j - d A B i (j + 1) + d A B (i + 1) (j + 1)

def pos (A B : JetFiltration K n) : Multiset ℤ :=
  ∑ᶠ p : ℕ × ℕ, Multiset.replicate (m A B p.1 p.2).toNat ((p.2 : ℤ) - (p.1 : ℤ))

end JetFiltration

def typeDeg (l : Multiset ℤ) : ℤ := l.sum

abbrev PositiveReals := {μ : ℝ // 0 < μ}

def lebesgue : MeasureTheory.Measure PositiveReals :=
  MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume

structure ShtukaCondition {K : Type*} [Field K] [CharZero K] {n m : ℕ} (𝒯 : Subgroup PositiveReals)
    (T : PositiveReals → JetFiltration K n) (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) : Prop where
  dense : Dense (𝒯 : Set PositiveReals)
  compact : ∃ x y : PositiveReals, ∀ μ, μ ∉ Set.Icc x y → T μ = 0
  left_const : ∀ μ, ∃ ν, ν < μ ∧ ∀ ξ ∈ Set.Ioc ν μ, T ξ = T μ
  strictMono : StrictMono a
  type_ne : ∀ i, l i ≠ Multiset.replicate n 0
  modification : ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ 𝒯, 1 < t.1 → t.1 < 1 + ε →
    (∀ μ, (∀ i, μ ∉ Set.Ioc (a i) (t * a i)) → T (μ / t) = T μ) ∧
      ∀ i, ∀ μ ∈ Set.Ioc (a i) (t * a i), (T (μ / t)).pos (T μ) = l i

end Verbatim

/-! ## Chapter 4 targets (stated) -/

section Classification

variable {K : Type*} [Field K] [CharZero K] {n m : ℕ}

/-- The band function with jumps at the legs: value `P k` on `(a_k, a_{k+1}]`,
where `k = #{i | a i < μ}`. -/
def bandOf (a : Fin m → PositiveReals) (P : Fin (m + 1) → JetFiltration K n)
    (μ : PositiveReals) : JetFiltration K n :=
  P ⟨(Finset.univ.filter fun i => a i < μ).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

/-- **Theorem 4.1 (classification).** `ShtukaCondition` holds iff `𝒯` is dense, the legs
increase, and `T` is the band function of a chain `0 = P₀, …, P_m = 0` whose consecutive
relative positions are the prescribed nonzero types. -/
theorem shtukaCondition_iff_chain (𝒯 : Subgroup PositiveReals) (T : PositiveReals → JetFiltration K n)
    (a : Fin m → PositiveReals) (l : Fin m → Multiset ℤ) :
    ShtukaCondition 𝒯 T a l ↔
      Dense (𝒯 : Set PositiveReals) ∧ StrictMono a ∧ (∀ i, l i ≠ Multiset.replicate n 0) ∧
        ∃ P : Fin (m + 1) → JetFiltration K n, P 0 = 0 ∧ P (Fin.last m) = 0 ∧
          (∀ i : Fin m, (P i.castSucc).pos (P i.succ) = l i) ∧ T = bandOf a P := by
  sorry

/-- **Corollary 4.2.** The dense subgroup `𝒯` is a dummy parameter. -/
theorem independent_of_dense_subgroup {𝒯 𝒯' : Subgroup PositiveReals}
    {T : PositiveReals → JetFiltration K n} {a : Fin m → PositiveReals} {l : Fin m → Multiset ℤ}
    (h : ShtukaCondition 𝒯 T a l) (h' : Dense (𝒯' : Set PositiveReals)) :
    ShtukaCondition 𝒯' T a l := by
  sorry

/-- **Corollary 4.3.** No legs ⇒ trivial shtuka. -/
theorem no_legs_trivial {𝒯 : Subgroup PositiveReals} {T : PositiveReals → JetFiltration K n}
    {a : Fin 0 → PositiveReals} {l : Fin 0 → Multiset ℤ} (h : ShtukaCondition 𝒯 T a l) : T = 0 := by
  sorry

/-- **Theorem 4.4 (degree formula).** `∫ c(T μ) dμ/μ = -∑ᵢ deg(lᵢ) · log aᵢ`
(this integral is `BandFunction.rk`, Defs.lean:146). -/
theorem rk_formula {𝒯 : Subgroup PositiveReals} {T : PositiveReals → JetFiltration K n}
    {a : Fin m → PositiveReals} {l : Fin m → Multiset ℤ} (h : ShtukaCondition 𝒯 T a l) :
    ∫ μ : PositiveReals, ((T μ).c : ℝ) / μ.1 ∂lebesgue = -∑ i, (typeDeg (l i) : ℝ) * Real.log (a i).1 := by
  sorry

end Classification

/-! ## Chapter 3 target (proved)

The image algebra of a nonsplit Kummer extension `0 → ℚ_ℓ(1) → E → ℚ_ℓ → 0` is the full
upper-triangular algebra `{y | y 1 0 = 0}`.  For EVERY linear functional `τ` the pairing
`(x, y) ↦ τ (x * y)` on it is degenerate, so trace duality (`ShtukaOf.algebra`, third clause)
can never be non-degenerate there, whatever `τ` is chosen. -/

section NotFrobenius

open Matrix

private lemma mul_eq_smul {K : Type*} [Field K] (x y : Matrix (Fin 2) (Fin 2) K)
    (hx0 : x 0 0 = 0) (hx1 : x 1 0 = 0) (hy : y 1 0 = 0) : x * y = y 1 1 • x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1, hy] <;> ring

theorem upperTriangular_no_frobenius_form {K : Type*} [Field K]
    (τ : Matrix (Fin 2) (Fin 2) K →ₗ[K] K) :
    ∃ x : Matrix (Fin 2) (Fin 2) K, x ≠ 0 ∧ x 1 0 = 0 ∧
      ∀ y : Matrix (Fin 2) (Fin 2) K, y 1 0 = 0 → τ (x * y) = 0 := by
  classical
  set A : Matrix (Fin 2) (Fin 2) K := !![0, 1; 0, 0] with hA
  set B : Matrix (Fin 2) (Fin 2) K := !![0, 0; 0, 1] with hB
  by_cases h : τ A = 0 ∧ τ B = 0
  · refine ⟨A, ?_, by simp [hA], fun y hy => ?_⟩
    · intro e
      have := congrFun (congrFun e 0) 1
      simp [hA] at this
    · rw [mul_eq_smul A y (by simp [hA]) (by simp [hA]) hy, map_smul, h.1, smul_zero]
  · refine ⟨τ B • A - τ A • B, ?_, by simp [hA, hB], fun y hy => ?_⟩
    · intro e
      apply h
      have e01 := congrFun (congrFun e 0) 1
      have e11 := congrFun (congrFun e 1) 1
      simp [hA, hB] at e01 e11
      exact ⟨e11, e01⟩
    · rw [mul_eq_smul _ y (by simp [hA, hB]) (by simp [hA, hB]) hy, map_smul, map_sub,
        map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring

end NotFrobenius

end LPI425

#print axioms LPI425.upperTriangular_no_frobenius_form
#print axioms LPI425.no_legs_trivial
