module

public import AbcConjecture.Foundations.JetTheory.LevelInduction
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Bands

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.WindowStep
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} [W.IsDense]

private theorem windowIndicator_mul_self₂ (μ : ℝ) : (windowIndicator η l μ * windowIndicator η l μ : ℝ) = windowIndicator η l μ := by
  by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
private theorem int_psi_sq (D : Digits W) (h : Par p η l) :
    ∫ μ, (psi η l μ * psi η l μ : ℝ) ∂logMeasure₂ p ≤ (η * l / 2) ^ 2 * wd η := by
  have m := D.m_mass
  rw [D.m_log (by have := h.p7; omega)] at m
  have := m.1
  rw [← h.integral_windowIndicator_moments.1, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun μ => by positivity)
    (((isBoundedBorelProfile_windowIndicator η l).integrable m.2.1).const_mul _) (.of_forall fun μ => ?_)
  obtain ⟨le, supp⟩ := h.psi_le μ
  by_cases hμ : μ ∈ win η l
  · simpa [windowIndicator, hμ, sq] using mul_self_le_mul_self (psi η l μ).2 le
  · simp [windowIndicator, hμ, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hμ))]

variable {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G) {G' q x : UniformVariablePoint W (j + 1)}
include h hG
theorem lift_mix (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • windowIndicator η l) fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E := by
  simpa [tsub_add_cancel_of_le hα] using (O.lift_smul_G h hG (1 - α)).box h hG (hG'.smul h hG α)
theorem inner_convex_combination_up (hG' : O.Lift 1 (windowIndicator η l) G') {α α' : ℝ≥0} (hα : α ≤ 1) (hα' : α' ≤ 1) {E} (hE : Unif E) :
    ip ((1 - α) • G.up (j + 1) E ⊞₂ α • G' E) ((1 - α') • G.up (j + 1) E ⊞₂ α' • G' E) = (j + α * α') * wd η := by
  have prod : ∀ μ, ((α • windowIndicator η l) μ * (α' • windowIndicator η l) μ : ℝ) = α * α' * windowIndicator η l μ := fun μ => by
    rw [← windowIndicator_mul_self₂ μ]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  rw [(lift_mix h hG hG' hα).inner_lift_eq h hG (lift_mix h hG hG' hα') hE]
  simp only [prod]
  rw [integral_const_mul, h.integral_windowIndicator_moments.1]
  push_cast
  ring
theorem nrm_q_le (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) {n : ℕ} (hn : j ≤ n) {E} (hE : Unif E) :
    nrm (q E) ≤ 2 * l * √(n + 1) := by
  have hl : 0 < l := by linarith [h.l2]
  have hn' : (j : ℝ) ≤ n := Nat.cast_le.2 hn
  have w₀ : 0 ≤ wd η := by linarith [h.wd_le.1, h.η0]
  have w₁ : wd η ≤ 1 := by linarith [h.wd_le.2.1, h.η4]
  have R : (WindowUpperEndNNReal η l * WindowUpperEndNNReal η l : ℝ) ≤ (2 * l) ^ 2 := by
    rw [sq]
    exact mul_self_le_mul_self (WindowUpperEndNNReal η l).2 (by rw [CutLift.coe_windowUpperEndNNReal h]; nlinarith [h.η4])
  have ψ : (η * l / 2) ^ 2 ≤ (2 * l) ^ 2 :=
    pow_le_pow_left₀ (by have := h.η0; positivity) (by nlinarith [h.η4]) 2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [← coneInner_self, hq.inner_lift_eq h hG hq hE, mul_pow, Real.sq_sqrt (by positivity), mul_add, mul_one]
  refine add_le_add (mul_le_mul R ((mul_le_of_le_one_right j.cast_nonneg w₁).trans hn') (by positivity)
    (sq_nonneg _)) ((int_psi_sq D h).trans ((mul_le_of_le_one_right (sq_nonneg _) w₁).trans ψ))
theorem lift_label (hG' : O.Lift 1 (windowIndicator η l) G') (hx : x = fOf G ∨ x = G') : ∃ S, MeasurableSet S ∧ win η l ⊆ S ∧
    O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) fun E => l.toNNReal • x E := by
  obtain rfl | rfl := hx
  · refine ⟨Set.univ, .univ, Set.subset_univ _, ?_⟩
    convert (O.lift_f h hG).smul h hG l.toNNReal using 1
    · simp
    · funext μ; simp
  · refine ⟨win η l, measurableSet_Ioo, subset_rfl, ?_⟩
    convert hG'.smul h hG l.toNNReal using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ win η l <;> simp [windowIndicator, hμ]
theorem curve_six (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) {S : Set ℝ} (hS : MeasurableSet S) (hA : win η l ⊆ S)
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {E₁ E₂} (hE : Unif (pair E₁ E₂)) :
    InInvariantPolarCone (hR p (NodesZeroTwoThree p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) ∧
    cut W (theta η l) (hR p (NodesZeroTwoThree p) (lab x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
      lab q (fun E => WindowUpperEndNNReal η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨q', hq', e⟩ := O.exists_cut_lift h hG hS hA hx
  refine ⟨by simpa using (hx.label_curve_near_digitModel h hG hE _ (CutLift.card_nodesZeroTwoThree h).ge (CutLift.six_notMem h)).2 0, (e E₁ E₂ hE).trans ?_⟩
  rw [lab, lab, hq'.unique h hG hq .rfl (unif_line hE _).1.fst]

end AbcFoundations.JetTheory.WindowStep
