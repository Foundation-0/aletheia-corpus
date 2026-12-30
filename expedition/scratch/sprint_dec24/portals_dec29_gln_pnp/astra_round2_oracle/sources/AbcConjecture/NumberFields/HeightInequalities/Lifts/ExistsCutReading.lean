import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace ExistsCutRead

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {j : ℕ}

omit [W.IsDense] in
theorem fix_labels {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E E₂)) (v : Fin 3) :
    Fix (pair E E₂) (y (ln E E₂ ((n3 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  fix_box ((hy.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1).mono (funOf_linearForm (FiniteVariables.funOf_fst _ _) (FiniteVariables.funOf_snd _ _) _))
    (((hy'.comp (balanced_red (Nat.le_succ j))).fix (unif_pair_iff.1 hE).2.1).mono
      (FiniteVariables.funOf_snd _ _))

theorem smul_cutPt (hp : 7 ≤ p) (θ : ℝ≥0) {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E E₂)) (g : Ren) :
    g • cutPt θ y y' E E₂ = cutPt θ y y' (variableMap₂ g E) (variableMap₂ g E₂) := by
  unfold cutPt
  rw [g_cutFiberAtSix hp hE.1 (fix_labels hy hy' hE) θ g]
  congr 1
  funext v
  rw [g_box, hy g _ (unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1, renameVar_ln,
    (hy'.comp (balanced_red (Nat.le_succ j))) g _ (unif_pair_iff.1 hE).2.1]

end ExistsCutRead

open ExistsCutRead in
theorem existsCutRead : ExistsCutRead := by
  intro p _ _ W _ j θ y y' hp hy hy'
  obtain ⟨A, hA, -⟩ := exists_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1)))
    (Z := fun _ : NameSampleSpace => (0 : ZMod 1)) ⟨∅, fun _ _ _ => rfl⟩
  set A₁ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : Unif (pair A₁ A₂) := hA
  have u₁ := (unif_pair_iff.1 hA).1
  obtain ⟨eqv, -⟩ := readOn_eqv u₁ (fix_fixedProj_apply A₁ (cutPt θ y y' A₁ A₂))
  refine ⟨_, eqv, fun E E₂ hE => ?_⟩
  obtain ⟨g, hg⟩ := conj' hA.1 hE.1 fun c => (hA.2 c).trans (hE.2 c).symm
  have g₁ : variableMap₂ g A₁ = E := congrArg (fun Z ω => (Z ω).1) hg
  have g₂ : variableMap₂ g A₂ = E₂ := congrArg (fun Z ω => (Z ω).2) hg
  rw [← g₁, readOn_spec (fix_fixedProj_apply _ _), renaming_smul_proj, smul_cutPt hp θ hy hy' hA, g₂]

end AbcNumberFields.E.LiftsP
