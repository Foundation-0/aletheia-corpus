module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizerSplitting.LowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MinimizerSplitting
open HCone

theorem dist_move_le {X : Type} [MetricSpace X] [MulAction Ren X] [IsIsometricSMul Ren X] (g : Ren) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, _root_.dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : LeveledPartitionPartyModel K} {ι Δ : Type} [Fintype ι]

def Splits (L : CurveLat W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : NameSampleSpace → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : NameSampleSpace → Γ) (x xc : ι → W.M.F) (x₀ : W.M.F) (χ : Fil L.S) (g : Ren) (δ : ℝ),
    Unif E → Indep E Z → (∀ i, InInvariantPolarCone (x i) ∧ Fix E (x i) ∧ InRange (xc i) R ∧ dist (xc i) (x i) ≤ τ) → InInvariantPolarCone x₀ →
    Fix E x₀ → InRange χ R → L.dgF χ ≠ ∞ → ϑ * (L.dgF χ).toReal ≤ 1 → (∀ i, dist (L.evF (ν i) χ) (x i) ≤ 3) →
    dist (L.evF 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (xc i ⊞₂ z i)) (xc i ⊞₂ z i) ≤ δ) →
    dist (g • (x₀ ⊞₂ u)) (x₀ ⊞₂ u) ≤ δ + D
end

theorem ev_width : ∀ᶠ s : Sc in adm, 0 < s.ti 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.ti 16 := by
  filter_upwards [ev_lam_ge 1, ev_J 4 21] with s hl hJ
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.ti; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.ti 16 := by rw [Sc.ti, inv_pow]; field_simp; ring

theorem ev_splits : ∀ᶠ s : Sc in adm, ∀ {K : Type} [Field K] [Infinite K] (W : LeveledPartitionPartyModel K) [W.IsDense]
    (L : CurveLat W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : NameSampleSpace → Δ)
    (z : ι → W.M.F) (ξ₀ : Fil L.S), Spread ν s.J⁻¹ → (∀ i, Fix Z (z i) ∧ InRange (z i) (s.lam ^ 5) ∧ nrm (z i) ≤ m) →
    L.IsMin ν (s.ti 16) z ξ₀ → InRange ξ₀ (s.lam ^ 5) →
    Splits L ν (s.ti 16) (s.lam ^ 5) (s.ti 17) (20 * √(m + 1)) Z z (L.evF 0 ξ₀) := by
  filter_upwards [split 16, ev_width, ev_lam_ge 1] with s hs ⟨hϑ, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z ξ₀ hν hz h₀ r₀
    Γ _ E x xc x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg near near₀ hg
  have hm : 0 ≤ m := (nrm_nonneg _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, InRange (xc i ⊞₂ z i) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exists_min hν hϑ (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x xc z x₀ 0 χ ξ₀ ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg near near₀ h₀ r₀ h r
  have close' : dist (L.evF 0 ξ) (x₀ ⊞₂ L.evF 0 ξ₀) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := isMin_g L hϑ.le g h h hg ⟨_, _, hν, hϑ, by positivity, hπ, range⟩ 0
  linarith [dist_move_le g (x₀ ⊞₂ L.evF 0 ξ₀) (L.evF 0 ξ), dist_comm (L.evF 0 ξ) (x₀ ⊞₂ L.evF 0 ξ₀)]

end AbcFoundations.JetTheory.MinimizerSplitting
