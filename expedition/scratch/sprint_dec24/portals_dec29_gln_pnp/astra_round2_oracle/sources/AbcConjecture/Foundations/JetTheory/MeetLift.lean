module

public import AbcConjecture.Foundations.JetTheory.LiftLabels
import AbcConjecture.Foundations.JetTheory.MeetLift.Main

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j} [W.IsDense]

theorem InvMember.meet_lift (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {q : UniformVariablePoint W (j + 1)}
    (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • psi η l) (meet W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.l2]
  have le : l ≤ hi η l := by rw [hi]; nlinarith [h.η0]
  refine MeetLift.lift_meet h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.psi_le μ).1, h.η4])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.psi_le μ).2.1 e)), smul_eq_mul, mul_zero]
theorem InvMember.exists_next (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G) {q : UniformVariablePoint W (j + 1)}
    (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) : ∃ G', O.Lift 1 (windowIndicator η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, Unif L →
      dist (meet W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.l2])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := InvMember.exists_lift_lim h hG (fun n => O.meet_lift h hG hq (one_le n)) ((isBoundedBorelProfile_windowIndicator η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => MeetLift.int_gap h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, MeetLift.dist_lift h hG (O.meet_lift h hG hq hρ) hq' hL]
  exact MeetLift.int_gap h hρ
theorem InvMember.Lift.good {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G) {G' : UniformVariablePoint W (j + 1)}
    (hG' : O.Lift 1 (windowIndicator η l) G') : Good D η l (j + 1) G' := by
  refine ⟨hG'.isNormalPoint₂, fun β E hE => hG'.unit h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.le_f_succ h hG'.isNormalPoint₂ (by simpa using hG'.le)
      ((O.lift_G h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.lift_f h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.near E hE using 1
    refine MeetLift.finsetBoxSum_congr fun i hi => congrArg (D.band · _) (funext fun μ => ?_)
    rw [MeetLift.digitProfile_of_window (γ := windowIndicator η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.mass h hG hE, h.integral_windowIndicator_moments.1]
    push_cast
    ring

end AbcFoundations.JetTheory
