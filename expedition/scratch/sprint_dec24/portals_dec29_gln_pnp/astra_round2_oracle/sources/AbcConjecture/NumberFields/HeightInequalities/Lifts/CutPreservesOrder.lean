import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone LocalPeriod

namespace CutOrder

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : UniformVariablePoint W (j + 1)} {x' y' : UniformVariablePoint W j}

omit [NeZero p] in
theorem cutPoint_line (θ : ℝ≥0) (y : UniformVariablePoint W (j + 1)) (y' : UniformVariablePoint W j) (E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))) :
    cutPt θ y y' (ln E₁ E₂ 6) E₂ = cutFiberAtSix θ fun v => y (ln E₁ E₂ (n3 v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold cutPt
  congr 1
  funext v
  congr 2
  funext ω
  simp only [ln]
  push_cast
  ring

theorem eqv_up {z : UniformVariablePoint W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (balanced_red (Nat.le_succ j))

theorem fix_labels (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E₁ E₂)) (v : ℤ) :
    Fix (pair E₁ E₂) (y (ln E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  fix_box ((hy.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE v)).1).mono (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) v))
    (((eqv_up hy').fix (unif_pair_iff.1 hE).2.1).mono (funOf_snd _ _))

variable [W.IsDense]

theorem label_swap (hd : CutDatum l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hA : Unif (pair A₁ A₂)) (hE : Unif (pair E₁ E₂))
    (hi : Indep (pair A₁ A₂) (pair E₁ E₂)) (v : ℤ) :
    (l • x (ln A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (ln E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ v) ⊞₂ y (ln E₁ E₂ v)) := by
  obtain ⟨uL, uA₂, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hA v)
  have hx' := WindowStep.isNormalPoint_up (Nat.le_succ j) hd.isNormalPoint₂.2.1
  refine box_swap iL (indep_pair_linearForm hi v) ((hd.isNormalPoint₂.1.inN _ uL).smul _) (fix_smul (hd.isNormalPoint₂.1.eqv.fix uL) _)
    ((hx'.inN _ uA₂).smul _) (fix_smul (hx'.eqv.fix uA₂) _)
    ((hy.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE v)).1).mono (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) v))
    (((eqv_up hy').fix (unif_pair_iff.1 hE).2.1).mono (funOf_snd _ _))

theorem dist_move (hp : 7 ≤ p) (hd : CutDatum l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, Unif (pair E E₂) → nrm (pr0 (cutPt θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hA : Unif (pair A₁ A₂)) (hE : Unif (pair E₁ E₂))
    (hi : Indep (pair A₁ A₂) (pair E₁ E₂)) (σ : Ren) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))) ≤ δ) :
    dist (σ • ((q (ln A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ cutPt θ y y' (ln E₁ E₂ 6) E₂))
      ((q (ln A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ cutPt θ y y' (ln E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := WindowStep.isNormalPoint_up (Nat.le_succ j) hd.isNormalPoint₂.2.1
  have split := hd.split A₁ A₂ (pair E₁ E₂) (fun v => y (ln E₁ E₂ (n3 v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => fix_labels hy hy' hE _
  have hπ' := hπ _ _ (uniform_pair_linearForm_right hE 6)
  rw [cutPoint_line] at hπ' ⊢
  set u := (q (ln A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    cutFiberAtSix θ fun v => y (ln E₁ E₂ (n3 v)) ⊞₂ y'.up (j + 1) E₂
  set w := cutFiberAtSix θ fun v => (l • x (ln A₁ A₂ (n3 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (ln E₁ E₂ (n3 v)) ⊞₂ y'.up (j + 1) E₂)
  have near : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have hZ : Loc (pair (pair A₁ A₂) (pair E₁ E₂)) := hA.1.pair hE.1
  have fl : ∀ v : Fin 3, Fix (pair (pair A₁ A₂) (pair E₁ E₂))
      ((l • x (ln A₁ A₂ (n3 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (ln E₁ E₂ (n3 v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨uL, uA₂, -⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hA (n3 v))
    refine fix_box (fix_box ?_ ?_) ((fix_labels hy hy' hE _).mono (funOf_snd _ _))
    · exact ((fix_smul (hd.isNormalPoint₂.1.eqv.fix uL) _).mono (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) _)).mono
        (funOf_fst _ _)
    · exact ((fix_smul (hx'.eqv.fix uA₂) _).mono (funOf_snd _ _)).mono (funOf_fst _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (dist_g_cutFiberAtSix hp hZ fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [label_swap hd hy hy' hA hE hi]
    exact hσ v
  have tri := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at tri
  linarith

theorem projection_boxSum_cutPoint (hp : 7 ≤ p) (hd : CutDatum l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : IsCutRead θ y y' y₄)
    {A₁ A₂ E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hA : Unif (pair A₁ A₂)) (hE : Unif (pair E₁ E₂))
    (hi : Indep (pair A₁ A₂) (pair E₁ E₂)) :
    prZ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) ((q (ln A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ cutPt θ y y' (ln E₁ E₂ 6) E₂) =
      q (ln A₁ A₂ 6) ⊞₂ y₄ (ln E₁ E₂ 6) := by
  obtain ⟨uL, uA₂, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hA 6)
  have hx' := WindowStep.isNormalPoint_up (Nat.le_succ j) hd.isNormalPoint₂.2.1
  rw [hr.2 _ _ (uniform_pair_linearForm_right hE 6)]
  refine fixedProj_pair_box_box iL (indep_pair_linearForm hi 6) (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) 6) (hd.isNormalPoint₂.2.2.inN _ uL)
    (hd.isNormalPoint₂.2.2.eqv.fix uL) ((hx'.inN _ uA₂).smul _) (fix_smul (hx'.eqv.fix uA₂) _) ?_
  rw [cutPoint_line]
  exact cutFiberAtSix_fix hp hE.1 (fun v => fix_labels hy hy' hE _) θ

theorem dist_move_read (hp : 7 ≤ p) (hd : CutDatum l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : IsCutRead θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, Unif (pair E E₂) → nrm (pr0 (cutPt θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hA : Unif (pair A₁ A₂)) (hE : Unif (pair E₁ E₂))
    (hi : Indep (pair A₁ A₂) (pair E₁ E₂)) (σ : Ren) {δ : ℝ}
    (keep : FunOf (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))) (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)))
    (keep' : FunOf (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))) ≤ δ) :
    dist (σ • (q (ln A₁ A₂ 6) ⊞₂ y₄ (ln E₁ E₂ 6))) (q (ln A₁ A₂ 6) ⊞₂ y₄ (ln E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← projection_boxSum_cutPoint hp hd hy hy' hr hA hE hi]
  exact (dist_smul_fixedProj_le keep keep' _).trans (dist_move hp hd hy hy' ht hπ hA hE hi σ hσ)

end CutOrder

open CutOrder in
theorem cutOrder : CutOrder := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := exists_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : NameSampleSpace => ())
  set E₁ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : Unif (pair E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := exists_indep (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : NameSampleSpace → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : Unif (pair A₁ A₂) := hA
  replace hi : Indep (pair A₁ A₂) (pair E₁ E₂) := hi
  have hx := hd.isNormalPoint₂.1
  have hx' := WindowStep.isNormalPoint_up (Nat.le_succ j) hd.isNormalPoint₂.2.1
  have hq := hd.isNormalPoint₂.2.2
  have uA₂ := (unif_pair_iff.1 hA).2.1
  have uE₂ := (unif_pair_iff.1 hE).2.1
  have uL : ∀ s, Unif (ln A₁ A₂ s) := fun s => (unif_pair_iff.1 (uniform_pair_linearForm_right hA s)).1
  have uL' : ∀ s, Unif (ln E₁ E₂ s) := fun s => (unif_pair_iff.1 (uniform_pair_linearForm_right hE s)).1
  have fL : ∀ s, FunOf (ln A₁ A₂ s) (pair A₁ A₂) := funOf_linearForm (funOf_fst _ _) (funOf_snd _ _)
  have fL' : ∀ s, FunOf (ln E₁ E₂ s) (pair E₁ E₂) := funOf_linearForm (funOf_fst _ _) (funOf_snd _ _)
  have uLL : ∀ s, Unif (pair (ln A₁ A₂ s) (ln E₁ E₂ s)) := fun s => unif_pair (uL s) (uL' s) (hi.mono (fL s) (fL' s))
  have uLL' : ∀ s, Unif (pair (ln E₁ E₂ s) (ln A₁ A₂ s)) := fun s =>
    unif_pair (uL' s) (uL s) (hi.symm.mono (fL' s) (fL s))
  have u₂ : Unif (pair (red p j ∘ A₂) (red p j ∘ E₂)) := WindowStep.unif_red_pair (Nat.le_succ j) (Nat.le_succ j)
    (unif_pair uA₂ uE₂ (hi.mono (funOf_snd _ _) (funOf_snd _ _)))
  have u₂' : Unif (pair (red p j ∘ E₂) (red p j ∘ A₂)) := WindowStep.unif_red_pair (Nat.le_succ j) (Nat.le_succ j)
    (unif_pair uE₂ uA₂ (hi.symm.mono (funOf_snd _ _) (funOf_snd _ _)))
  have red₂ : ∀ z : UniformVariablePoint W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (red p j ∘ A₂) ω + (red p j ∘ E₂) ω :=
    fun z => congrArg z (WindowStep.red_comp_add (Nat.le_succ j) _ _)
  have red₂' : ∀ z : UniformVariablePoint W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (red p j ∘ E₂) ω + (red p j ∘ A₂) ω :=
    fun z => congrArg z (WindowStep.red_comp_add (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, σE⟩ := exists_add₂ hA hi (funOf_fst E₁ E₂) (funOf_snd E₁ E₂)
    have σL : ∀ s, variableMap₂ σ (ln A₁ A₂ s) = fun ω => ln A₁ A₂ s ω + ln E₁ E₂ s ω := fun s => by
      rw [renameVar_ln, σ₁, σ₂, linearForm_add]
    have σL' : ∀ s, variableMap₂ σ (ln E₁ E₂ s) = ln E₁ E₂ s := fun s => renameVar_eq_of_funOf σE (fL' s)
    have σE₂ : variableMap₂ σ E₂ = E₂ := renameVar_eq_of_funOf σE (funOf_snd _ _)
    have part : variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) =
        pair (fun ω => ln A₁ A₂ 6 ω + ln E₁ E₂ 6 ω) (ln E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (σL 6) ω) (congrFun (σL' 6) ω)
    have keep : FunOf (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))) (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have keep' : FunOf (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))) ≤ 2 * d := by
      intro v
      rw [g_box, g_box, g_box, smul_comm σ l, smul_comm σ l, (eqv_up hd.isNormalPoint₂.2.1.eqv) σ _ uA₂, hx.eqv σ _ (uL _),
        σL, σ₂, (eqv_up hy').fix uE₂ σ σE₂, hy.fix (uL' _) σ (σL' _), red₂]
      exact (dist_box _ _ _ _).trans ((add_le_add (h₂ _ _ u₂) (h₁ _ _ (uLL _))).trans_eq (by ring))
    have main := dist_move_read hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [g_box, hq.eqv σ _ (uL 6), σL, hr.1.fix (uL' 6) σ (σL' 6)] at main
    exact leUpToDist_of_one_pair hq.eqv hr.1 (uLL 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_add₂ hE hi.symm (funOf_fst A₁ A₂) (funOf_snd A₁ A₂)
    have σL' : ∀ s, variableMap₂ σ (ln E₁ E₂ s) = fun ω => ln E₁ E₂ s ω + ln A₁ A₂ s ω := fun s => by
      rw [renameVar_ln, σ₁, σ₂, linearForm_add]
    have σL : ∀ s, variableMap₂ σ (ln A₁ A₂ s) = ln A₁ A₂ s := fun s => renameVar_eq_of_funOf σA (fL s)
    have σA₂ : variableMap₂ σ A₂ = A₂ := renameVar_eq_of_funOf σA (funOf_snd _ _)
    have part : variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) =
        pair (ln A₁ A₂ 6) (fun ω => ln E₁ E₂ 6 ω + ln A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (σL 6) ω) (congrFun (σL' 6) ω)
    have keep : FunOf (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))) (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have keep' : FunOf (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) (variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [pair, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (ln A₁ A₂ (n3 v)) ⊞₂ y (ln E₁ E₂ (n3 v)))) ≤ 2 * d := by
      intro v
      rw [g_box, g_box, g_box, smul_comm σ l, smul_comm σ l, (eqv_up hd.isNormalPoint₂.2.1.eqv).fix uA₂ σ σA₂,
        hx.eqv.fix (uL _) σ (σL _), (eqv_up hy') σ _ uE₂, hy σ _ (uL' _), σ₂, σL', red₂']
      refine (dist_box _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₂ _ _ u₂'
      · rw [box_comm (l • _), box_comm (l • _)]
        exact h₁ _ _ (uLL' _)
    have main := dist_move_read hp hd hy hy' hr ht hπ hA hE hi σ keep keep' hσ
    rw [g_box, hq.eqv.fix (uL 6) σ (σL 6), hr.1 σ _ (uL' 6), σL', box_comm (q _), box_comm (q _)] at main
    exact leUpToDist_of_one_pair hr.1 hq.eqv (uLL' 6) (main.trans_eq (by ring))


end AbcNumberFields.E.LiftsP
