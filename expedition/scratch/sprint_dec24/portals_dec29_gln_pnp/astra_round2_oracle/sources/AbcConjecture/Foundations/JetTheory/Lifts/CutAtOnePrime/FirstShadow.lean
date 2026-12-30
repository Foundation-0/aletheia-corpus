module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime.BoxShifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone LocalPeriod LocalCut

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {Γ Δ : Type} {n : ℕ}

theorem Sh.near {lam η : ℝ} {T : Tower W n lam η} {q : ℕ} [NeZero q] {j δ e} {yo yo' : (NameSampleSpace → ZMod q) → W.M.F}
    (h : Sh T j δ yo) (h' : Eqv yo') {X : NameSampleSpace → ZMod q} (hX : Unif X) (hd : dist (yo X) (yo' X) ≤ e) :
    Sh T j (δ + 2 * e) yo' := by
  have all : ∀ X', Unif X' → dist (yo X') (yo' X') ≤ e := fun X' hX' => (dist_eqv h.eqv h' hX hX').trans_le hd
  refine ⟨h', fun X' hX' E hE hi => ?_, fun E E' hE => ?_⟩
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_box_right _ _ _).trans
      (dist_comm (yo X') _ ▸ all X' hX')) (h.dn X' hX' E hE hi)
      ((dist_box_right _ _ _).trans (all X' hX'))).trans_eq ?_)
    ring
  · refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three ((dist_box_left _ _ _).trans
      (dist_comm (yo _) _ ▸ all _ (unif_add hE))) (h.up E E' hE)
      ((dist_box_left _ _ _).trans (all E (unif_pair_iff.1 hE).1))).trans_eq ?_)
    ring

namespace LocalCut
variable [W.IsDense]
omit [NeZero p] in
theorem up_F [Fintype Γ] [AddCommGroup Γ] (hp : 7 ≤ p) {l θ ϱ : ℝ≥0} (hϱ : θ + ϱ = 3 * l) {X₀ C : NameSampleSpace → Γ}
    {Z : NameSampleSpace → Δ} (h₀ : Unif X₀) (hi : Indep X₀ Z) (hC : FunOf C Z) {y : Fin 3 → W.M.F} (hy : ∀ v, Fix Z (y v))
    {g : Ren} (g₀ : variableMap₂ g X₀ = X₀) (gC : variableMap₂ g C = fun ω => C ω + X₀ ω)
    (gy : ∀ v, g • (l • FZ W X₀ ⊞₂ y v) = l • FZ W X₀ ⊞₂ y v) :
    g • prZ C (cutFiberAtSix θ y) ⊞₂ ϱ • FZ W X₀ = prZ C (cutFiberAtSix θ y) ⊞₂ ϱ • FZ W X₀ := by
  have fF : ∀ c : ℝ≥0, Fix X₀ (c • FZ W X₀) := fix_smul (fix_varFiltration h₀.1)
  have split : (cutFiberAtSix θ fun v => l • FZ W X₀ ⊞₂ y v) = ϱ • FZ W X₀ ⊞₂ cutFiberAtSix θ y := by
    rw [cutFiberAtSix, integerNodeFiber_smul_FZ_box (threeNodes_injective_algebraicClosure hp) h₀ hi hy, Nat.cast_ofNat, ← hϱ, cut_F h₀ hi (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hy 6) le_self_add,
      add_tsub_cancel_left]
  have keep := g_cutFiberAtSix hp (h₀.1.pair hi.2.1) (y := fun v => l • FZ W X₀ ⊞₂ y v)
    (fun v => fix_box ((fF l).mono (funOf_fst _ _)) ((hy v).mono (funOf_snd _ _))) θ g
  simp only [gy, split] at keep
  have part : variableMap₂ g (pair X₀ C) = pair X₀ fun ω => C ω + X₀ ω := 
    funext fun ω => Prod.ext (congrFun g₀ ω) (congrFun gC ω)
  have := dist_smul_fixedProj_le (g := g) (Z := pair X₀ C) (part ▸ by fun_of) (part ▸ fun ω ω' e => ?_)
    (ϱ • FZ W X₀ ⊞₂ cutFiberAtSix θ y)
  · rw [keep, dist_self, dist_le_zero, proj_pair_box_left hi hC ((inInvariantPolarCone_variableFiltration h₀.1).smul ϱ) (fF ϱ) (cutFiberAtSix_fix hp hi.2.1 hy θ),
      g_box, fF ϱ g g₀] at this
    rw [box_comm, this, box_comm]
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (by rw [e₁])))

variable {s : Sc} {T : Tower W n s.lam s.eta} {κ ℓ : ℝ} (ok : Ok (p ^ n) s.lam s.eta (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : Sizes s (p ^ n) q q')
include ok hj
omit hp in
theorem G_hat {E E' : NameSampleSpace → ZMod (p ^ n)} {V : NameSampleSpace → ℤ} (h : Hat s E V) (h' : Hat s E' V) :
    dist (s.lN • T.G j E) (s.lN • T.G j E') ≤ s.lam * κ := by
  simpa only [Sc.lN, ok.coe_lam] using ok.fano.near₀ (eqv_smul (T.GIsNormalPoint j hj.le).eqv s.lN)
    ((T.G_le j hj.le).smul s.lN) h.1 h'.1 (prob_hat_ne_le h h')

include hp sz
section Labels
variable {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) (hi : Indep B.X (pair E B.Y)) {ys : W.M.F}
  (hys : ys = cutFiberAtSix (thetaNNReal s.eta s.lam) fun v => s.lN • FZ W (ShiftedBoxVariable B (n3 v)) ⊞₂ s.lN • T.G j E)
include hE hi hys
theorem dn_cutFiberAtSix (hEY : pr (fun ω => E ω ≠ rs _ (iv B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : nrm (pr0 ys) ≤ π) :
    LeShift (3 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π) + 2 * s.lam * κ) (T.q j) (ShiftedBoxVariable B 6)
      (fun x => (x.val : ZMod (p ^ n))) (prZ (ShiftedBoxVariable B 6) ys) := by
  have vZ := funOf_shiftedBoxVariable B (funOf_fst B.X (pair E B.Y)) (funOf_trans (funOf_snd _ _) (funOf_snd _ _))
  have EZ : FunOf E (pair B.X (pair E B.Y)) := by fun_of
  have VZ : FunOf (rs (p ^ n) (iv B.X)) (pair B.X (pair E B.Y)) := by fun_of
  have small : ∀ v : ℕ, v ≤ 6 →
      pr (fun ω => ln (rs _ (iv B.X)) E v ω ≠ ((ShiftedBoxVariable B v ω).val : ZMod (p ^ n))) ≤ 2 * s.J⁻¹ ^ 4 := fun v hv => by
    have := sz.prob_ln_ne_residue_le B (prob_eq_zero_of_forall_not₃ (A := fun ω => rs (p ^ n) (iv B.X) ω ≠ _) fun _ h => h rfl).le hEY hv
    simp only [rs, iv, Int.cast_natCast] at this ⊢
    linarith [sz.share, sz.share_nonneg]
  have small6 := small 6 le_rfl
  rw [Nat.cast_ofNat] at small6
  refine leShift_fixedProj ok hp hj (.inl rfl) (hi.1.pair hi.2.1) hE EZ VZ (c := fun v => s.lN • FZ W (ShiftedBoxVariable B (n3 v)))
    (fun v => fix_smul ((fix_varFiltration (hi.1.variableMap₅ _)).mono (vZ _)) _) (fun v L hL iL => ?_) hys hπ (vZ 6) small6
  have hf := eqv_smul (T.f_normalPoint j hj).eqv s.lN
  have le := (T.f_le j hj).smul s.lN
  have ti := shift_box_eq hf le hL (indep_right iL (vZ (n3 v))) fun x => (x.val : ZMod (p ^ n))
  have cost := ok.fano.near₀ hf le (shift hL iL (funOf_linearForm VZ EZ (n3 v))).1
    (shift (f := fun ω => ((ShiftedBoxVariable B (n3 v) ω).val : ZMod (p ^ n))) hL iL fun _ _ e => by simp only [vZ _ _ _ e]).1
    ((prob_mono₃ fun ω h e => h (congrArg (L ω + ·) e)).trans (small _ (threeNodes_le_six v)))
  rw [show (s.lN : ℝ) = s.lam from ok.coe_lam] at cost
  exact le_trans (ti ▸ dist_box_left _ _ _) cost

theorem up_cutFiberAtSix : LeUpToDist 0 (readOn (ShiftedBoxVariable B 6) (prZ (ShiftedBoxVariable B 6) ys)) fun X => hiN s.eta s.lam • FZ W X := by
  have vZ := funOf_shiftedBoxVariable B (funOf_fst B.X (pair E B.Y)) (funOf_trans (funOf_snd _ _) (funOf_snd _ _))
  have uX : ∀ v, Unif (ShiftedBoxVariable B v) := fun v => (unif_pair_iff.1 (sz.uniform_pair_shiftedBoxVariable B v)).1
  have fF : ∀ v, Fix (pair B.X (pair E B.Y)) (s.lN • FZ W (ShiftedBoxVariable B v)) := fun v =>
    fix_smul ((fix_varFiltration (uX v).1).mono (vZ v)) _
  have fG : Fix (pair B.X (pair E B.Y)) (s.lN • T.G j E) :=
    fix_smul (((T.GIsNormalPoint j hj.le).eqv.fix hE).mono (by fun_of)) _
  obtain ⟨X₀, h₀, i₀⟩ := exists_indep (ZMod q) (hi.1.pair hi.2.1)
  obtain ⟨g, gX, gS⟩ := exists_add (f := X₀) (unif_pair_iff.1 (B.unif sz.two sz.two')).1 (i₀.assoc hi).2
    (funOf_fst _ _)
  have g₀ : variableMap₂ g X₀ = X₀ := renameVar_eq_of_funOf gS (funOf_fst _ _)
  have gE : variableMap₂ g E = E := renameVar_eq_of_funOf gS (by fun_of)
  have gv := renameVar_Xv B gX (renameVar_eq_of_funOf gS (by fun_of))
  have upair : ∀ v, Unif (pair (ShiftedBoxVariable B v) X₀) := fun v => unif_pair (uX v) h₀ (indep_right i₀ (vZ v)).symm
  have keep := up_F hp ok.th_add_hi h₀ i₀ (vZ 6) (fun v => fix_box (fF (n3 v)) fG) g₀ (gv 6) fun v => by
    rw [(N_cancel_var i₀ ((inInvariantPolarCone_variableFiltration h₀.1).smul _) (fix_smul (fix_varFiltration h₀.1) _) (fF _) fG).2, g_box, Sc.lN, ← smul_box,
      smul_comm g, smul_comm g, g_box, smul_varFiltration g h₀.1, smul_varFiltration g (uX _).1, (T.GIsNormalPoint j hj.le).eqv g _ hE, g₀, gE, gv,
      box_comm (FZ W X₀), varFiltration_le_self _ _ (upair _), box_comm (FZ W X₀)]
  obtain ⟨eqv, base⟩ := readOn_eqv (uX 6) (fix_fixedProj_apply (ShiftedBoxVariable B 6) ys)
  refine leUpToDist_of_one_pair eqv (eqv_smul equivariant_varFiltration _) (upair 6) ?_
  rw [← gv, readOn_spec (fix_fixedProj_apply _ ys), base, hys, keep, dist_self]

theorem sh_cutFiberAtSix (hEY : pr (fun ω => E ω ≠ rs _ (iv B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5) {π : ℝ} (hπ : nrm (pr0 ys) ≤ π) :
    Sh T j (5 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * π)) (readOn (ShiftedBoxVariable B 6) (prZ (ShiftedBoxVariable B 6) ys)) := by
  have uX := (unif_pair_iff.1 (sz.uniform_pair_shiftedBoxVariable B 6)).1
  refine ⟨(readOn_eqv uX (fix_fixedProj_apply _ ys)).1, fun X' hX' L hL iL => ?_,
    fun X X' hX => (up_cutFiberAtSix ok hp hj B sz hE hi hys X X' hX).trans ?_⟩
  · obtain ⟨g, rfl⟩ := exists_conj uX hX'
    rw [readOn_spec (fix_fixedProj_apply _ ys)]
    exact (leShift_renameVar (T.q_normalPoint j hj).eqv (dn_cutFiberAtSix ok hp hj B sz hE hi hys hEY hπ) g L hL iL).trans_eq (by ring)
  · have := ok.lam_nonneg
    have := ok.kappa_nonneg
    positivity
end Labels

theorem one_core : ∃ z : W.M.F, Fix (pair B.X B.Y) z ∧
    (∀ E, Hat s E (iv B.Y) → dist z (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E) ≤ 2 * (s.lam * κ)) ∧
    ∀ π, nrm (pr0 (cQ (thetaNNReal s.eta s.lam) B z)) ≤ π →
      Sh T j (17 * (s.lam * κ) + 2 * √(20 * s.lam * ℓ * (π + 6 * (s.lam * κ))))
        (readOn B.X6 (prZ B.X6 (cQ (thetaNNReal s.eta s.lam) B z))) := by
  have uXY := B.unif sz.two sz.two'
  obtain ⟨uX, uY, iXY⟩ := unif_pair_iff.1 uXY
  obtain ⟨E₀, h₀, p₀⟩ := sz.existsUniformApproxResidueSnd B.Y uY
  obtain ⟨E, hE, hi, pE⟩ := exists_hat_indep (V := rs _ (iv B.Y)) iXY.symm (by fun_of) h₀
  have hat : Hat s E (iv B.Y) := ⟨hE, (pE.trans p₀).trans (by linarith [sz.share, sz.share_nonneg])⟩
  set z := prZ (pair B.X B.Y) (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E)
  have fz : Fix (pair B.X B.Y) z := fix_fixedProj_apply _ _
  have near : ∀ E', Hat s E' (iv B.Y) → dist z (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E') ≤ 2 * (s.lam * κ) :=
    fun E' hE' => by
      have h₁ := dist_fixedProj_le_bruhatTits (pair B.X B.Y) (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E) (δ := s.lam * κ) fun g hg => by
        rw [g_box, fix_smul (fix_varFiltration uX.1) _ g (renameVar_eq_of_funOf hg (funOf_fst _ _)), smul_comm g,
          (T.GIsNormalPoint j hj.le).eqv g _ hE]
        exact (dist_box_right _ _ _).trans (G_hat ok hj (hat_of_fix hat uXY.1 (by fun_of) hg) hat)
      have h₂ := (dist_box_right (s.lN • FZ W B.X) _ _).trans (G_hat (T := T) ok hj hat hE')
      linarith [dist_triangle_left z (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E') (s.lN • FZ W B.X ⊞₂ s.lN • T.G j E)]
  refine ⟨z, fz, near, fun π hπ => ?_⟩
  set ys := cutFiberAtSix (thetaNNReal s.eta s.lam) fun v => s.lN • FZ W (ShiftedBoxVariable B (n3 v)) ⊞₂ s.lN • T.G j E with hys
  have uX6 := (unif_pair_iff.1 (sz.uniform_pair_shiftedBoxVariable B 6)).1
  have close : dist ys (cQ (thetaNNReal s.eta s.lam) B z) ≤ 6 * (s.lam * κ) := by
    refine (cutFiberAtSix_lip hp (uXY.1.pair hE.1) uXY.1 (fun v => fix_box (fix_smul ((fix_varFiltration (uX.1.variableMap₅ _)).mono
      (funOf_trans (funOf_shiftedBoxVariable B (funOf_fst _ _) (funOf_snd _ _) _) (funOf_fst _ _))) _)
      (fix_smul (((T.GIsNormalPoint j hj.le).eqv.fix hE).mono (funOf_snd _ _)) _)) (fun v => fix_g B fz _) _).trans
      ((Finset.sum_le_card_nsmul _ _ (2 * (s.lam * κ)) fun v _ => ?_).trans_eq (by simp; ring))
    have := near _ (sz.hat_Y B hat (n3 v))
    rwa [← _root_.dist_smul (B.g (n3 v)), g_box, smul_comm (B.g _), smul_comm (B.g _), smul_varFiltration _ uX.1,
      (T.GIsNormalPoint j hj.le).eqv _ _ (hE.variableMap₃ _), renameVar_renameVar_inv, dist_comm] at this
  have main := sh_cutFiberAtSix ok hp hj B sz hE hi.symm hys (pE.trans p₀) ((norm_invariantProj_le _ _).trans (add_le_add hπ close))
  obtain ⟨eqv, base⟩ := readOn_eqv uX6 (fix_fixedProj_apply (ShiftedBoxVariable B 6) (cQ (thetaNNReal s.eta s.lam) B z))
  refine (main.near eqv uX6 (e := 6 * (s.lam * κ)) ?_).mono (le_of_eq (by ring))
  rw [base, (readOn_eqv uX6 (fix_fixedProj_apply _ ys)).2]
  exact (fixedProj_lipschitz _ _ _).trans close

end LocalCut
end AbcFoundations.JetTheory
