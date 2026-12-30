module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.FirstShadow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalCut
open HCone LocalPeriod

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {Γ Δ : Type} {n : ℕ}

omit [NeZero p] in
theorem dist_le_of_le_le [Fintype Γ] [AddCommGroup Γ] {x : (NameSampleSpace → Γ) → W.M.F} (hx : IsNormalPoint x) {ϱ : ℝ≥0}
    (h : ShiftLe x fun E => ϱ • FZ W E) {E : NameSampleSpace → Γ} (hE : Unif E) {y : W.M.F} (hy : Fix E y) {β γ Q : ℝ}
    (low : LeShift β x E id y) (high : LeUpToDist β (readOn E y) x) (hγ : nrm (pr0 y) + β ≤ γ) (hQ : nrm (x E) ≤ Q) :
    dist y (x E) ≤ √(γ * (4 * Q + γ)) := by
  obtain ⟨eqv, base⟩ := readOn_eqv hE hy
  have o2 : nrm (x E) ^ 2 - β * nrm (x E) ≤ ip (x E) y := norm_sq_sub_le_inner hx h hE.1 (f := id) hE hy low
  have o3 := norm_le_of_leUpToDist eqv hx high hE
  rw [base] at o3
  obtain ⟨E', hE', i'⟩ := exists_indep Γ hE.1
  have β0 : 0 ≤ β := dist_nonneg.trans (low E' hE' i')
  have p0 := nrm_nonneg (pr0 y)
  have x0 := nrm_nonneg (x E)
  have sq : nrm y ^ 2 ≤ (nrm (x E) + γ) ^ 2 := pow_le_pow_left₀ (nrm_nonneg y) (by linarith) 2
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq, coneInner_comm]
  nlinarith [mul_le_mul_of_nonneg_left hQ (by linarith : 0 ≤ γ), mul_le_mul_of_nonneg_right (by linarith : β ≤ γ) x0]

section Labels
variable {lam η τ κ ℓ δ π : ℝ} {T : Tower W n lam η} (ok : Ok (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : Mid T j δ yh) {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (hE : Unif (pair E₁ E₂))
  {ys : W.M.F} (hys : ys = cutFiberAtSix (thetaNNReal η lam) fun v => yh (ln E₁ E₂ (n3 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : nrm (pr0 ys) ≤ π)
include mid hE
omit [W.IsDense] in
theorem fix_projectedShadow (v : ℤ) : Fix (pair E₁ E₂) (yh (ln E₁ E₂ v)) :=
  (mid.eqv.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE v)).1).mono (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) v)
include ok hp hj hys hπ
theorem low_cutFiberAtSix (hτ : 0 ≤ τ) :
    LeShift (3 * δ + 2 * √(20 * lam * ℓ * π) + 2 * lam * κ) (T.q j) (ln E₁ E₂ 6) id (prZ (ln E₁ E₂ 6) ys) :=
  leShift_fixedProj ok hp hj (.inr rfl) hE.1 (unif_pair_iff.1 hE).2.1 (funOf_snd _ _) (funOf_fst _ _)
    (fun v => fix_projectedShadow mid hE (n3 v)) (fun _ _ hL iL => mid.low _ _ (unif_pair hL (unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1
      (indep_right iL (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) _)))) hys hπ
    (funOf_linearForm (funOf_fst _ _) (funOf_snd _ _) 6) ((prob_eq_zero_of_forall_not₃ fun _ h => h rfl).trans_le hτ)
theorem high_cutFiberAtSix :
    LeUpToDist (3 * δ + 2 * √(20 * lam * ℓ * π)) (readOn (ln E₁ E₂ 6) (prZ (ln E₁ E₂ 6) ys)) (T.q j) := by
  have hG := T.GIsNormalPoint j hj.le
  have hq := T.q_normalPoint j hj
  obtain ⟨A, hA, hi⟩ := exists_indep (ZMod (p ^ n) × ZMod (p ^ n)) hE.1
  set A₁ : NameSampleSpace → ZMod (p ^ n) := fun ω => (A ω).1
  set A₂ : NameSampleSpace → ZMod (p ^ n) := fun ω => (A ω).2
  replace hA : Unif (pair A₁ A₂) := hA
  replace hi : Indep (pair A₁ A₂) (pair E₁ E₂) := hi
  obtain ⟨σ, σ₁, σ₂, σA⟩ := exists_add₂ hE hi.symm (funOf_fst A₁ A₂) (funOf_snd A₁ A₂)
  have uA₂ := (unif_pair_iff.1 hA).2.1
  have uE₂ := (unif_pair_iff.1 hE).2.1
  have fL : ∀ s, FunOf (ln A₁ A₂ s) (pair A₁ A₂) := funOf_linearForm (funOf_fst _ _) (funOf_snd _ _)
  have fL' : ∀ s, FunOf (ln E₁ E₂ s) (pair E₁ E₂) := funOf_linearForm (funOf_fst _ _) (funOf_snd _ _)
  have uL : ∀ s, Unif (ln A₁ A₂ s) := fun s => (unif_pair_iff.1 (uniform_pair_linearForm_right hA s)).1
  have uL' : ∀ s, Unif (ln E₁ E₂ s) := fun s => (unif_pair_iff.1 (uniform_pair_linearForm_right hE s)).1
  have uLL : ∀ s, Unif (pair (ln E₁ E₂ s) (ln A₁ A₂ s)) := fun s =>
    unif_pair (uL' s) (uL s) (hi.symm.mono (fL' s) (fL s))
  have σL : ∀ s, variableMap₂ σ (ln A₁ A₂ s) = ln A₁ A₂ s := fun s => renameVar_eq_of_funOf σA (fL s)
  have σL' : ∀ s, variableMap₂ σ (ln E₁ E₂ s) = fun ω => ln E₁ E₂ s ω + ln A₁ A₂ s ω := fun s => by
    rw [renameVar_ln, σ₁, σ₂, linearForm_add]
  have fys : Fix (pair E₁ E₂) ys := hys ▸ cutFiberAtSix_fix hp hE.1
    (fun v => fix_box (fix_projectedShadow mid hE _) (fix_smul ((hG.eqv.fix uE₂).mono (funOf_snd _ _)) _)) _
  have main := stability_of_split_labels ok hp hj (.inl rfl) hA hi uE₂ (funOf_snd _ _) (fun v => fix_projectedShadow mid hE (n3 v)) σ (δ := δ)
    ?_ (fun v => ?_) hys hπ
  rotate_left
  · rw [g_box, hG.eqv σ _ uA₂, hG.eqv σ _ uE₂, σ₂, renameVar_eq_of_funOf σA (funOf_snd _ _), box_comm, box_comm (T.G j A₂)]
    exact T.G_flat j hj.le _ _ (unif_pair uE₂ uA₂ (hi.symm.mono (funOf_snd _ _) (funOf_snd _ _)))
  · rw [g_box, smul_comm σ, (T.f_normalPoint j hj).eqv σ _ (uL _), σL, mid.eqv σ _ (uL' _), σL', box_comm,
      box_comm (_ • T.f j _)]
    exact mid.high _ _ (uLL _)
  have part : variableMap₂ σ (pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) = pair (ln A₁ A₂ 6) fun ω => ln E₁ E₂ 6 ω + ln A₁ A₂ 6 ω :=
    funext fun ω => Prod.ext (congrFun (σL 6) ω) (congrFun (σL' 6) ω)
  have proj := (dist_smul_fixedProj_le (g := σ) (Z := pair (ln A₁ A₂ 6) (ln E₁ E₂ 6)) (part ▸ by fun_of) (part ▸ fun ω ω' e =>
    Prod.ext (Prod.mk.inj e).1 (add_right_cancel ((Prod.mk.inj e).2.trans (by rw [(Prod.mk.inj e).1])))) _).trans main
  rw [fixedProj_pair_box_box (unif_pair_iff.1 (uniform_pair_linearForm_right hA 6)).2.2 (indep_pair_linearForm hi 6) (fL' 6) (hq.inN _ (uL 6)) (hq.eqv.fix (uL 6))
    ((hG.inN _ uA₂).smul _) (fix_smul (hG.eqv.fix uA₂) _) fys, g_box, hq.eqv σ _ (uL 6), σL] at proj
  obtain ⟨eqv, base⟩ := readOn_eqv (uL' 6) (fix_fixedProj_apply (ln E₁ E₂ 6) ys)
  refine leUpToDist_of_one_pair eqv hq.eqv (uLL 6) ?_
  rwa [← σL', readOn_spec (fix_fixedProj_apply _ ys), base, box_comm, box_comm _ (T.q j _)]
end Labels

variable {s : Sc} {T : Tower W n s.lam s.eta} {κ ℓ δ : ℝ} (ok : Ok (p ^ n) s.lam s.eta (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : Sizes s (p ^ n) q q')
  {yh : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (mid : Mid T j δ yh)
include ok hj mid
omit hp in
theorem dist_projectedShadow_hat_le {E₁ E₂ E₁' E₂' : NameSampleSpace → ZMod (p ^ n)} {V₁ V₂ : NameSampleSpace → ℤ} (h₁ : Hat s E₁ V₁) (h₂ : Hat s E₂ V₂)
    (h₁' : Hat s E₁' V₁) (h₂' : Hat s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.lN • T.G j E₂) (yh E₁' ⊞₂ s.lN • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.fano.near mid.eqv mid.up h₁.1 h₁'.1 (prob_hat_ne_le h₁ h₁')
  rw [ok.coe_lam] at this
  linarith [dist_box (yh E₁) (s.lN • T.G j E₂) (yh E₁') (s.lN • T.G j E₂'), G_hat (T := T) ok hj h₂ h₂']

include sz in
omit hp in
theorem exists_center {E₁ E₂ : NameSampleSpace → ZMod (p ^ n)} (h₁ : Hat s E₁ (iv B.X)) (h₂ : Hat s E₂ (iv B.Y)) :
    ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧ ∀ E₁' E₂', Hat s E₁' (iv B.X) → Hat s E₂' (iv B.Y) →
      dist z (yh E₁' ⊞₂ s.lN • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have lXY := (B.unif sz.two sz.two').1
  refine ⟨prZ (pair B.X B.Y) (yh E₁ ⊞₂ s.lN • T.G j E₂), fix_fixedProj_apply _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have near := dist_fixedProj_le_bruhatTits (pair B.X B.Y) (yh E₁ ⊞₂ s.lN • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [g_box, mid.eqv g _ h₁.1, smul_comm g, (T.GIsNormalPoint j hj.le).eqv g _ h₂.1]
    exact dist_projectedShadow_hat_le ok hj mid (hat_of_fix h₁ lXY (by fun_of) hg) (hat_of_fix h₂ lXY (by fun_of) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add near (dist_projectedShadow_hat_le ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))

include hp sz
theorem four_core : ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
    (∀ E₁ E₂, Hat s E₁ (iv B.X) → Hat s E₂ (iv B.Y) →
      dist z (yh E₁ ⊞₂ s.lN • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → nrm (pr0 (cQ (thetaNNReal s.eta s.lam) B z)) ≤ π →
      nrm (pr0 (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, Hat s E (iv B.X6) →
        dist (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.unif sz.two sz.two'
  obtain ⟨uX6, uY, i6⟩ := unif_pair_iff.1 (sz.uniform_pair_shiftedBoxVariable B 6)
  have sh := sz.share
  have sh0 := sz.share_nonneg
  obtain ⟨Es₀, us₀, ps₀⟩ := sz.fit _ uX6
  obtain ⟨Es, us, is, ps⟩ := exists_hat_indep (V := rs _ (iv (ShiftedBoxVariable B 6))) i6 (fun _ _ e => by rw [rs, rs, iv, iv, e]) us₀
  obtain ⟨E₀, u₀, p₀⟩ := sz.existsUniformApproxResidueSnd _ uY
  obtain ⟨E₂, u₂, i₂, p₂⟩ := exists_hat_indep (V := rs _ (iv B.Y)) is.symm (by fun_of) u₀
  replace ps := ps.trans ps₀
  replace p₂ := p₂.trans p₀
  have iE₂ : Indep E₂ (pair Es (ShiftedBoxVariable B 6)) := indep_left i₂ (funOf_fst _ _)
  set E₁ := ln Es E₂ (-6)
  have hE : Unif (pair E₁ E₂) := uniform_pair_linearForm_right (unif_pair us u₂ (indep_right iE₂ (funOf_fst _ _)).symm) _
  have six : ln E₁ E₂ 6 = Es := funext fun ω => by simp [E₁, ln]
  have p₁ := sz.prob_linearForm_neg_six_ne_residue_le B ps p₂
  have hat₂ : Hat s E₂ (iv B.Y) := ⟨u₂, by linarith⟩
  have hatv : ∀ v : Fin 3, Hat s (ln E₁ E₂ (n3 v)) (iv (ShiftedBoxVariable B (n3 v))) := fun v =>
    ⟨(unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1, by linarith [sz.prob_ln_ne_residue_le B p₁ p₂ (threeNodes_le_six v)]⟩
  obtain ⟨z, fz, near⟩ := exists_center ok hj B sz mid ⟨(unif_pair_iff.1 hE).1, by linarith⟩ hat₂
  refine ⟨z, fz, near, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := cQ (thetaNNReal s.eta s.lam) B z
  have fu : Fix (pair B.X B.Y) u := cutFiberAtSix_fix hp uXY.1 (fun v => fix_g B fz _) _
  set ys := cutFiberAtSix (thetaNNReal s.eta s.lam) fun v => yh (ln E₁ E₂ (n3 v)) ⊞₂ s.lN • T.G j E₂ with hys
  have fy : ∀ v : Fin 3, Fix (pair E₁ E₂) (yh (ln E₁ E₂ (n3 v)) ⊞₂ s.lN • T.G j E₂) := fun v =>
    fix_box (fix_projectedShadow mid hE _) (fix_smul (((T.GIsNormalPoint j hj.le).eqv.fix u₂).mono (funOf_snd _ _)) _)
  have close : dist ys u ≤ 3 * e := by
    refine (cutFiberAtSix_lip hp hE.1 uXY.1 fy (fun v => fix_g B fz _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (near _ _ (sz.hat_X B (hatv v)) (sz.hat_Y B hat₂ (n3 v))).trans he
    rwa [← _root_.dist_smul (B.g (n3 v)), g_box, smul_comm (B.g _), mid.eqv _ _ ((hatv v).1.variableMap₃ _),
      (T.GIsNormalPoint j hj.le).eqv _ _ (u₂.variableMap₃ _), renameVar_renameVar_inv, renameVar_renameVar_inv, dist_comm] at this
  have close' : dist (prZ Es ys) (prZ (ShiftedBoxVariable B 6) u) ≤ 3 * e := by
    rw [← fixedProj_eq_of_fix_pair iE₂ (funOf_fst _ _) ((cutFiberAtSix_fix hp hE.1 fy _).mono
        (funOf_pair (funOf_linearForm (funOf_snd _ _) (funOf_fst _ _) _) (funOf_fst _ _))),
      ← fixedProj_eq_of_fix_pair is.symm (funOf_snd _ _) (fu.mono (funOf_X B 6))]
    exact (fixedProj_lipschitz _ _ _).trans close
  have hπs := (norm_invariantProj_le _ _).trans (add_le_add hπ close)
  have low := low_cutFiberAtSix ok hp hj mid hE hys hπs (by positivity)
  have high := high_cutFiberAtSix ok hp hj mid hE hys hπs
  rw [six] at low high
  have cost : 0 ≤ 2 * s.lam * κ := by have := ok.lam_nonneg; have := ok.kappa_nonneg; positivity
  have main := dist_le_of_le_le (T.q_normalPoint j hj) (T.q_le j hj) us (fix_fixedProj_apply Es ys) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right cost))
    ((add_le_add_left ((norm_invariantProj_le _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.q_nrm j hj _ us).trans hQ)
  have last := (ok.fano.near₀ (T.q_normalPoint j hj).eqv (T.q_le j hj) us hat.1
    (prob_hat_ne_le ⟨us, ps.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.hi_le ok.kappa_nonneg)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (prZ Es ys) _ ▸ close') main last)

end AbcFoundations.JetTheory.LocalCut
