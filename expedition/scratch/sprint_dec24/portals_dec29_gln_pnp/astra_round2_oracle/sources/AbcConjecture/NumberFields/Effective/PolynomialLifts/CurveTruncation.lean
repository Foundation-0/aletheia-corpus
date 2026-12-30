module
public import AbcConjecture.Foundations.JetTheory.LiftLabels
import AbcConjecture.NumberFields.Effective.PolynomialLifts.CurveTruncation.Split

@[expose] public section
open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations HCone JetTheory
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {D : Digits W} {η l η' l' : ℝ} {G : UniformVariablePoint W j} [W.IsDense]

theorem cut_on_set (O : InvMember D η l G) (h : JetTheory.Par p η l) (hG : Good D η l j G) (h' : JetTheory.Par p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : UniformVariablePoint W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (WindowUpperEndNNReal η' l') (S.indicator (psi η' l')) q ∧ ∀ E₁ E₂, Unif (pair E₁ E₂) →
      cut W (theta η' l') (hR p (NodesZeroTwoThree p) (lab x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        lab q (fun E => WindowUpperEndNNReal η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨γp, γm, hb⟩ := JetTheory.CutLift.exists_curveProfiles h'
  obtain ⟨g, hg⟩ := JetTheory.CutLift.exists_base (j := j) h
  let K : Cut.CutSet := ⟨S, hS⟩
  have hu := WittJets.ForeignWeight.curve h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := Cut.exists_lim (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have hE₀ := JetTheory.CutLift.unif_plane g zero_ne_one
  have base := hq.label_eq_of_line_mod_prime h hG hE₀ _ (JetTheory.CutLift.isUnit_linePairMatrix h) (6 : ZMod p)
    ((JetTheory.CutLift.digit_val₂ 6).trans ((mul_one _).symm.trans (congrArg _ JetTheory.CutLift.digit_one.symm)))
  have fix : Fix (JetTheory.CutLift.vE p j 0) (prZ (JetTheory.CutLift.vE p j 0) Φ) := (proj_cone (cone_fix _).1 (cone_fix _).2 Φ).1
  rw [hg.lin_zero, hg.lin_one, (readOn_eqv (JetTheory.CutLift.gen_carryVariable 0).unif fix).2, box_comm, ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := JetTheory.CutLift.exists_conj hE₀ hE
  obtain rfl : variableMap₂ σ (fE (fr g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : variableMap₂ σ (fE (fr g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : UniformVariablePoint W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • lab x (fun E => c • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1)) s =
        lab x (fun E => c • G.up (j + 1) E) (variableMap₂ σ (fE (fr g 0))) (variableMap₂ σ (fE (fr g 1))) s := fun c hx s => by
    obtain ⟨u, u', -⟩ := unif_pair_iff.1 (unif_line hE₀ s).1
    rw [lab, g_box, hx σ _ u, (JetTheory.CutLift.isNormalPoint_smul (JetTheory.CutLift.isNormalPoint_up_succ h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.isNormalPoint₂.eqv, ← (hΦ.cut (hΦ.fix h hG)).trans base,
    g_cut σ (hu.fix.inPlus (JetTheory.CutLift.gen_two zero_ne_one).unif.1), smul_rationalNodeFiber]
  simp only [move _ hx.isNormalPoint₂.eqv]

end AbcNumberFields.E.LiftsP
