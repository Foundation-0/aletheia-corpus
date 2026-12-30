module

public import AbcConjecture.Foundations.JetTheory.LiftCone.Main
import AbcConjecture.Foundations.JetTheory.LiftCurves.CurveBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace InvMember
variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G)
variable {ϱ ϱ' : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : UniformVariablePoint W (j + 1)}
include h hG
theorem Lift.label_inU_and_image (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (s) :
    InFrameCone G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (lab q (fun E => ϱ • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1)) s) ∧
    O.gr (lab q (fun E => ϱ • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1)) s) =
      O.Z.F γ (planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) s) ⊞₂ ϱ • (O.G' (fr g 0) ⊞₂ O.G' (fr g 1)) := by
  obtain ⟨mem, gr⟩ := LiftCurves.gr_framePairLabel_smul_up h hG hq g s
  exact ⟨mem, gr⟩
theorem Lift.gr_rationalNodeFiber (hq : O.Lift ϱ γ q) (g : FinitaryGLZModPow p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.gr (hR p C (lab q (fun E => ϱ • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (fr g 0) ⊞₂ O.G' (fr g 1)) ⊞₂
        hR p C (fun v => O.Z.F γ (planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) v)) s :=
  (LiftCurves.gr_curve h hG hq g C s).2.trans (box_comm _ _)
variable {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.curve_box_indep (hq : O.Lift ϱ γ q) {Δ : Type} {Z : NameSampleSpace → Δ} (hZ : Indep (pair E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, Fix Z (y v)) (s) :
    hR p C (fun v => lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      hR p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ hR p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := LiftCurves.exists_conj_indep hE hZ
  have move := LiftCurves.smul_label_eq_label_renameVar hq.isNormalPoint₂.eqv (LiftCurves.lift_smul_G O h hG ϱ).isNormalPoint₂.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [g_box, smul_rationalNodeFiber, move, e₁, e₂]
  exact LiftCurves.split h hG hq C (fun v hv => ⟨I, ((hy v hv).smul σ).livesOn hI, off⟩) s
theorem Lift.label_curve_near_digitModel (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    Near (XiV W (j + 1) ![E₁, E₂]) (hR p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • DigitModelSum D η l j E₁ E₂ ⊞₂ digitModelCurve D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, InInvariantPolarCone (hR p C (lab q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • XiV W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := LiftCurves.exists_conj hE
  have hy := LiftCurves.lift_smul_G O h hG ϱ
  refine (digit_label_curve_norm_le_and_shape h hq.prof hq.isNormalPoint₂.eqv hy.isNormalPoint₂.eqv hq.near hy.near hE C s).2 (le_of_eq ?_) h3 hs
  rw [← LiftCurves.g_nrm σ, smul_rationalNodeFiber]
  simp only [LiftCurves.smul_label_eq_label_renameVar hq.isNormalPoint₂.eqv hy.isNormalPoint₂.eqv hE σ, e₁, e₂]
  rw [LiftCurves.nrm_curve h hG hq, (curve_formula_nrm C).choose_spec.2.2 _ O.Z _ _ (LiftCurves.indep_fr 1) γ hq.prof, O.law h hG]
theorem Lift.curve_nrm_mix {G' : UniformVariablePoint W (j + 1)} (hG' : O.Lift 1 (windowIndicator η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (wd η) ≤ C.card * α) (s) :
    let Ga : ℝ≥0 → UniformVariablePoint W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • lab (Ga α) (G.up (j + 1)) E₁ E₂ v
    nrm (hR p C x s) ^ 2 = C.card ^ 2 * nrm (x s) ^ 2 - 2 * C.card * α * lo η l * (hi η l - lo η l) +
      (hi η l ^ 2 - lo η l ^ 2) ∧
    dist (hR p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • hR p C x s) (lab (Ga (α - (C.card : ℝ≥0)⁻¹)) (Ga (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * wd η) / C.card := by
  intro Ga c x
  obtain ⟨σ, e₁, e₂⟩ := LiftCurves.exists_conj hE
  have eqv : ∀ α, Eqv (Ga α) := fun α g E u => by
    simp only [Ga, g_box, smul_comm g, LiftCurves.eqv_G h hG g E u, hG'.isNormalPoint₂.eqv g E u]
  have move : LiftCurves.framePairLabel (fun E => c • Ga α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, LiftCurves.smul_label_eq_label_renameVar (eqv α) (LiftCurves.eqv_G h hG) hE σ, e₁, e₂]
    exact (smul_box _ _ _).symm
  have last : ∀ a b, LiftCurves.framePairLabel (Ga a) (Ga b) 1 s = σ • lab (Ga a) (Ga b) E₁ E₂ s := fun a b => by
    rw [LiftCurves.smul_label_eq_label_renameVar (eqv a) (eqv b) hE σ, e₁, e₂]
  have six := LiftCurves.six_a h hG hG' hα 1 C hk s
  dsimp only at six
  rwa [move, last, ← smul_rationalNodeFiber, LiftCurves.g_nrm, LiftCurves.g_nrm, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at six
set_option linter.unusedVariables false in
theorem Lift.curve_dist_label (hq : O.Lift (WindowUpperEndNNReal η l) (psi η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := lab q (fun E => WindowUpperEndNNReal η l • G.up (j + 1) E) E₁ E₂
    dist (hR p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(wd η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := LiftCurves.exists_conj hE
  rw [← dist_smul σ, smul_comm σ, smul_rationalNodeFiber]
  simp only [Φ, LiftCurves.smul_label_eq_label_renameVar hq.isNormalPoint₂.eqv (LiftCurves.lift_smul_G O h hG _).isNormalPoint₂.eqv hE σ, e₁, e₂]
  exact LiftCurves.six_b h hG hq 1 C s
end InvMember

end AbcFoundations.JetTheory
