module

public import AbcConjecture.Foundations.JetTheory.LevelInduction
import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.Curve
import AbcConjecture.Foundations.WittJets.ExactJets.Monotonicity.Meet
import AbcConjecture.Foundations.WittJets.ExactJets.ChangeOfWeight
import AbcConjecture.Foundations.JetTheory.WindowStep.Lifts
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Bands
import all AbcConjecture.Foundations.JetTheory.Level

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.Add
open HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : UniformVariablePoint W j} {O : InvMember D η l G} {O' : InvMember D η' l' G'}

private theorem lift_smul_f (O : InvMember D η l G) (h : JetTheory.Par p η l) (hG : Good D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • fOf G E := by
  convert (O.lift_f h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem psi_le (h' : JetTheory.Par p η' l') (sub : win η' l' ⊆ win η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    psi η' l' μ ≤ (WindowUpperEndNNReal η' l' • windowIndicator η l) μ := by
  by_cases mem : μ ∈ win η l
  · have low : psi η' l' μ ≤ WindowUpperEndNNReal η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [windowIndicator, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.psi_le μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem toNNReal_le_windowRadius (h : JetTheory.Par p η l) : l.toNNReal ≤ WindowUpperEndNNReal η l :=
  Real.toNNReal_le_toNNReal (by rw [hi]; nlinarith [h.η0, h.l2])

variable (h : JetTheory.Par p η l) (h' : JetTheory.Par p η' l') (hG : Good D η l j G) (hG' : Good D η' l' j G') (le : ShiftLe G' G)
include h h' hG hG' le

private theorem exists_lift (O : InvMember D η l G) {q' : UniformVariablePoint W (j + 1)} (hq' : O'.Lift (WindowUpperEndNNReal η' l') (psi η' l') q') :
    ∃ q, O.Lift (WindowUpperEndNNReal η' l') (psi η' l') q ∧ ShiftLe q' q := by
  have hf := lift_smul_f O h hG l'.toNNReal
  have hf' := lift_smul_f O' h' hG' l'.toNNReal
  have hy := fun c => (O.lift_smul_G h hG c).isNormalPoint₂
  have hy' := fun c => (O'.lift_smul_G h' hG' c).isNormalPoint₂
  obtain ⟨q, hq, six⟩ := cut_foreign_weight O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have f_le : ShiftLe (fOf G') (fOf G) := fOf_le hG'.isNormalPoint₂.eqv (hG'.le_F h') hG.isNormalPoint₂.eqv le
  have G_le : ShiftLe (G'.up (j + 1)) (G.up (j + 1)) := WindowStep.le_up j.le_succ le
  have eqv := eqv_plane hf.isNormalPoint₂.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, le_of_plane (s := (6 : ZMod p)) hq'.isNormalPoint₂ (hy' (WindowUpperEndNNReal η' l')) hq.isNormalPoint₂.eqv (hy (WindowUpperEndNNReal η' l')) ?_⟩
  exact le_cut (θ := theta η' l') (C := NodesZeroTwoThree p) (s := (6 : ZMod p)) (eqv_plane hf'.isNormalPoint₂.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.curve_box_indep h' hG' hE.fst _ hE.indep _ (fun v _ => (eqv v).fix hE.snd) _)
    (fun E => normal_plane hq'.isNormalPoint₂ (hy' _) _) (fun E => normal_plane hq.isNormalPoint₂ (hy _) _)
    (fun E hE => WindowStep.curve_six h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => six _ _ hE)
    (le_plane hf'.isNormalPoint₂ (hy' _) hf.isNormalPoint₂.eqv (hy _).eqv (f_le.smul _) (G_le.smul _))

theorem le_step (sub : win η' l' ⊆ win η l) {G₁ G₁' q q' : UniformVariablePoint W (j + 1)} (hG₁ : Good D η l (j + 1) G₁)
    (step : IsStep D η l G G₁ q) (step' : IsStep D η' l' G' G₁' q') : ShiftLe G₁' G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', near⟩ := step'
  obtain ⟨q'', hq'', le₁⟩ := exists_lift h h' hG hG' le O hq'
  have big := lift.smul h hG (WindowUpperEndNNReal η' l')
  have le₂ : ShiftLe q' fun E => WindowUpperEndNNReal η' l' • G₁ E := le₁.trans hq'.isNormalPoint₂.eqv hq''.isNormalPoint₂ big.isNormalPoint₂.eqv
    (hq''.mono h hG big (mul_one _).ge fun μ hμ => psi_le h' sub hμ.1)
  have le₃ : ∀ ρ : ℝ≥0, 1 ≤ ρ → ShiftLe (meet W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, Unif E → meet W l'.toNNReal (fun E => (ρ * WindowUpperEndNNReal η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.meet_smul_eq h ((toNNReal_le_windowRadius h').trans (le_mul_of_one_le_left' hρ)) hE
      have isNormalPoint₂ := isNormalPoint_smul₂ hG₁.isNormalPoint₂ (ρ * WindowUpperEndNNReal η' l')
      refine le_congr_right (le_meet (isNormalPoint_smul₂ hq'.isNormalPoint₂ ρ) isNormalPoint₂ _ (O'.meet_lift h' hG' hq' hρ).isNormalPoint₂
        ⟨meet_eqv isNormalPoint₂.eqv _, fun E hE => top E hE ▸ (hG₁.isNormalPoint₂.inN E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine le_of_smul (Real.toNNReal_pos.2 (by linarith [h'.l2] : 0 < l')).ne'
    (le_of_tendsto (fun n => le₃ _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (near _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end AbcFoundations.WittJets.Add
