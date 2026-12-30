module
public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.TwoSidedBounds
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.CutAtPrime
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {K : Type} [Field K] [Infinite K] {W : LeveledPartitionPartyModel K}
private theorem _root_.AbcNumberFields.LiftsT.ev_copies (c : ℕ)
    (hbe0 : 14 * c + 7 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.ti (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.ti (c + 1) ^ 2 := by
  filter_upwards [AbcNumberFields.LiftsT.ev_lam_ge 20 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J 64 (14 * c + 6) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s hl hJ₁ hJ
  clear hbe0
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.ti, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.ti (c + 1) ^ 2 := by rw [Sc.ti, inv_pow]; field_simp; ring
theorem _root_.AbcNumberFields.LiftsT.split (c : ℕ)
    (hbe0 : 14 * c + 7 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ {K : Type} [Field K] [Infinite K] (W : LeveledPartitionPartyModel K) [W.IsDense]
    (L : CurveLat W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : NameSampleSpace → Γ) (Z : NameSampleSpace → Δ) (x xc z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ ξ₀ ξ : Fil L.S),
    Spread ν s.J⁻¹ → s.ti c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → Unif E → Indep E Z →
    (∀ i, InInvariantPolarCone (x i) ∧ Fix E (x i) ∧ InRange (xc i) R ∧ dist (xc i) (x i) ≤ s.ti (c + 1)) → InInvariantPolarCone x₀ → Fix E x₀ →
    (∀ i, Fix Z (z i) ∧ InRange (z i) R ∧ nrm (z i) ≤ m) →
    InRange χ R → L.dgF χ ≠ ∞ → ϑ * (L.dgF χ).toReal ≤ 1 →
    (∀ i, dist (L.evF (ν i) χ) (x i) ≤ 3) → dist (L.evF c₀ χ) x₀ ≤ 3 →
    L.IsMin ν ϑ z ξ₀ → InRange ξ₀ R → L.IsMin ν ϑ (fun i => xc i ⊞₂ z i) ξ → InRange ξ (2 * R) →
    dist (L.evF c₀ ξ) (x₀ ⊞₂ L.evF c₀ ξ₀) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [AbcNumberFields.LiftsT.ev_copies c (AbcNumberFields.LiftsT.lv (by intro _ _; omega))] with s ⟨hl, hJ, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x xc z x₀ c₀ χ ξ₀ ξ
    hν hϑ hR _ hE hi hx n₀ f₀ hz hχ fin dgχ near near₀ h₀ r₀ h r
  clear hbe0
  have pos : 0 < s.lam := by linarith
  have hϑ₀ : 0 ≤ ϑ := le_trans (by unfold Sc.ti; positivity) hϑ
  have hϑ₁ : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hϑ (by positivity))
    rw [Sc.ti, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.ti (c + 1) ≤ 1 / 20 := by
    rw [Sc.ti, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact MinimizerSplitting.split_core hν (by positivity) (one_le_pow₀ (by linarith)) hϑ₁ hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin dgχ
    near near₀ h₀ r₀ (isMin_fix L hϑ₀ (fun i => (hz i).1) h₀) h r
end AbcFoundations.JetTheory
