/- Reading edition
Proves the leading space description by transporting integral span membership through
additive maps, Wronskian products and scalar multiplication, then combining spanning
families in several weights.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

namespace LeadingSpaceStep

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem additive_map_mem_integralSpan {A B : Set F} (f : F → F) (hAdd2 : ∀ a a', f (a + a') = f a + f a')
    (hSmul19 : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ linearCombinations (valuationReal b) B) {a : F}
    (h : a ∈ linearCombinations (valuationReal b) A) : f a ∈ linearCombinations (valuationReal b) B :=
  map_mem_integral_span (b := b) { toFun := f, map_add' := hAdd2, map_smul' := hSmul19 } hf h

theorem wronskian_mul_mem_integralSpan (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ linearCombinations (valuationReal b) (.range e)) (hy : y ∈ linearCombinations (valuationReal b) (.range e))
    (hz : z ∈ linearCombinations (valuationReal b) (.range e')) : (x * D y - y * D x) * z ∈ linearCombinations (valuationReal b) T := by
  refine additive_map_mem_integralSpan (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine additive_map_mem_integralSpan (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine additive_map_mem_integralSpan (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact subset_integralSpan (hT i i' l)

theorem mul_mem_integral_span_of_range {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ linearCombinations (valuationReal b) (.range e)) : c * y ∈ linearCombinations (valuationReal b) T := by
  refine additive_map_mem_integralSpan (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact subset_integralSpan (hT l)

theorem smul_mem_integral_span_of_range {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ linearCombinations (valuationReal b) (.range e)) : q • y ∈ linearCombinations (valuationReal b) T := by
  refine additive_map_mem_integralSpan (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact subset_integralSpan (hT l)

theorem valuation_mul_le_one2 {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem valuation_pow_le_one2 {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end LeadingSpaceStep

open LeadingSpaceStep in
theorem leading_space_description : LeadingSpaceStep := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG hGBound hφ hLast
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have hGSmall := hG 17 (by simp)
  have hGLarge := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have hKappaCube : b (κ ^ 3) ≤ 1 := valuation_pow_le_one2 hκ 3
  unfold quadraticMultiplierSet
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact smul_mem_integral_span (valuation_mul_le_one2 hμ hKappaCube) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := hLast _ (hGLarge.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine additive_map_mem_integralSpan (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact wronskian_mul_mem_integralSpan X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (hGSmall.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact smul_mem_integral_span hKappaCube (mul_mem_integral_span_of_range (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (hGLarge.2 _ hh))
      · by_cases hqZero5 : q = 0
        · have hq' : q' = 0 := by
            rw [hqZero5, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact zero_mem_integral_span
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' hqZero5).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ gaussSupNormUnitBall X b 32 := hGBound ⟨_, h2.1 i, h, hh, rfl⟩
          exact smul_mem_integral_span (valuation_mul_le_one2 ht (valuation_pow_le_one2 hκ 2)) (smul_mem_integral_span_of_range q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
