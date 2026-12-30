import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementRational

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory HCone AbcFoundations.JetTheory.LocalCut

namespace LiftCut

section Word
variable [AbcNumberFields.LiftsT.LiftLevelAtScale] {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

theorem word (hA : HeightLaws d C) (h₀ : 10 ≤ C₀) (c : ℕ) [AbcNumberFields.LiftsT.Bd (C : ℝ)]
    (hbe0 : 36 * c + 183 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm,
    ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F) (R D : ℝ) (zo : ∀ p, (𝒮 p).W.M.F)
    (θ : ℝ≥0), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (AbcNumberFields.LiftsT.tt s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Fix (pair B.X B.Y) (zo p)) → (θ : ℝ) ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2) (3 * D + s.lam ^ C') ∧ Most (s.ti c) fun p =>
      dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ B.X6 (cQ θ B (zo p)))) ≤
          3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) + 20 ∧
        nrm (pr0 (cQ θ B (zo p))) ≤ 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) + 20) := by
  obtain ⟨C₁, eqn1, pre⟩ := AbcNumberFields.LiftsT.op_six_neg hA h₀ (c + 3) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, eqn2, proj⟩ := AbcNumberFields.LiftsT.op_proj (n := n) hA h₀ (c + 3) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    AbcNumberFields.LiftsT.cop (n := n) hA h₀ (c + 3) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_seven_le h₀,
    AbcNumberFields.LiftsT.ev_lam_ge 18 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_lam 1 2 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J 3 m (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_J_ge 2 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_ti_le_atScale 5 0 c (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale]
    with s pre proj cop seven hl tl ht hm hJ small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D zo θ hq hq' ent hz hR hD fix hθ
  clear hbe0 eqn1 eqn2
  have h1 : 1 ≤ s.lam := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have τ1 : s.ti (c + 3) ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le (c + 3))
  have τc : 5 * s.ti (c + 3) ≤ s.ti c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨pw (by omega), pw (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (AbcNumberFields.LiftsT.tt s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), pw (show c + 1 ≤ c + 2 by omega), pw (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tl (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.entropy_coordinateRestriction B hq hq'] at ent
  obtain ⟨v, ratv, -, nearv⟩ := pre (fun i => B.g (n3 i) • z) R D B.I θ (fun _ => hz.g hA _)
    (hR.trans (pw (by omega))) hD ent hθ
  obtain ⟨u, ratu, -, nearuP⟩ := proj 𝒮 (CoordinateRestriction₂ B.I) v _ _ (fun p => hZ p.1 (fun i => (n3 i : ℤ))
    (fun i => B.g (n3 i) • zo p) 6 ⊞₂ θ • negCoordinateFiltration (𝒮 p).W B.I) (uniform_coordinateRestriction _).1 ratv (by linarith) (by linarith)
  have loc6 : Loc B.X6 := Loc.variableMap₅ ⟨_, dependsOn_coord q B.lX⟩ _
  obtain ⟨w, ratw, -, nearwP⟩ := proj 𝒮 B.X6 u _ _ (fun p => cQ θ B (zo p)) loc6 ratu (by linarith) (by linarith)
  have copu := cop 𝒮 u _ _ (fun p => cQ θ B (zo p)) ratu (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (ratw.g hA _).mono (by linarith) (by linarith [step m]),
    (((nearv.and nearuP).and nearwP).and copu).mono (by linarith [pos (c + 3)]) ?_⟩
  rintro p ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩
  have h₁ := h₁ fun i => (𝒮 p).inc (B.g (n3 i) • zo p)
  rw [← Lift.shadow_eq_fixedProj B hq hq' (seven p) _ (fix p), Site.inc_box, Site.inc_smul, Site.inclusion_negCoordinateFiltration,
    Site.inclusion_integerNodeFiber _ (threeNodes_injective_algebraicClosure (seven p))] at h₂
  have lab : ∀ g : Ren, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).inc (g • zo p)) = dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (zo p)) :=
    fun g => by rw [reduction_smul, Site.inc_act, _root_.dist_smul]
  simp only [lab, Fin.sum_univ_three] at h₁
  have h₂ := h₂.trans (add_le_add_left h₁ _)
  rw [reduction_smul, smul_inv_smul]
  exact ⟨by linarith, by linarith [pos (c + 3)]⟩
end Word

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {s : Sc} {n : ℕ}

omit [Fact p.Prime] in
theorem reduction_comp_line {m : ℕ} (h : m ≤ n) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (c : ℤ) :
    red p m ∘ ln E₁ E₂ c = ln (red p m ∘ E₁) (red p m ∘ E₂) c := by
  have hr : ∀ x : ZMod (p ^ n), red p m x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) x := fun x => by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, red]
  funext ω
  simp only [Function.comp, ln, hr, map_add, map_mul, map_intCast]

theorem prob_rename_ne_residue {m : ℕ} [NeZero m] {E : NameSampleSpace → ZMod m} {V : NameSampleSpace → ℤ} (hE : Loc E) (hV : Loc V) (g : Ren) :
    pr (fun ω => variableMap₂ g E ω ≠ rs m (variableMap₂ g V) ω) = pr (fun ω => E ω ≠ rs m V ω) :=
  prob_renameVar g (Vars.loc₂ hE hV fun e v => e ≠ (v : ZMod m))

theorem exists_center (hBall : ProjectionInBall) {Wb : ResData p} {lam η : ℝ} (S : Site Wb n lam η) {m : ℕ}
    [NeZero m] {X : NameSampleSpace → ZMod m} (hX : Unif X) {i : ℕ} (hi : i ≤ n) {x : UniformVariablePoint S.W i} (hx : Eqv x)
    {E₀ : NameSampleSpace → ZMod (p ^ n)} (h₀ : Hat s E₀ (iv X)) (r : Wb.M.F) (e : ℝ) : ∃ a : S.W.M.F, Fix X a ∧
      ((∀ E, Hat s E (iv X) → dist r (S.inc (x.up n E)) ≤ e) → dist r (S.inc a) ≤ e) := by
  have ex : Eqv fun F : NameSampleSpace → ZMod (p ^ n) => x (red p i ∘ F) := hx.comp (balanced_red hi)
  refine ⟨prZ X (x.up n E₀), fix_fixedProj_apply _ _, fun H => hBall S hX.1 h₀.1.1 (ex.fix h₀.1) fun g hg => ?_⟩
  rw [ex g E₀ h₀.1]
  exact H _ (hat_of_fix h₀ hX.1 (funOf_iv' X) hg)

variable {W : ResData p} [W.IsDense] {q q' : ℕ} [NeZero q] [NeZero q']

omit [W.IsDense] in
theorem fix_label {j : ℕ} {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E E₂)) (v : Fin 3) :
    Fix (pair E E₂) (y (ln E E₂ ((n3 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) E₂) :=
  fix_box ((hy.fix (uniform_pair_linearForm_right hE _).fst).mono fun ω ω' h => by
      simp only [ln, Prod.mk.injEq] at h ⊢
      rw [h.1, h.2])
    (((hy'.comp (balanced_red (Nat.le_succ j))).fix hE.snd).mono (LocalPeriod.funOf_snd _ _))

theorem g_cutPt (hp : 7 ≤ p) {j : ℕ} (θ : ℝ≥0) {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j} (hy : Eqv y) (hy' : Eqv y')
    {E E₂ : NameSampleSpace → ZMod (p ^ (j + 1))} (hE : Unif (pair E E₂)) (g : Ren) :
    g • cutPt θ y y' E E₂ = cutPt θ y y' (variableMap₂ g E) (variableMap₂ g E₂) := by
  rw [cutPt, cutPt, g_cutFiberAtSix hp hE.1 (fix_label hy hy' hE) θ g]
  congr 1
  funext v
  rw [g_box, hy g _ (uniform_pair_linearForm_right hE _).fst, (hy'.comp (balanced_red (Nat.le_succ j))) g _ hE.snd]
  rfl

theorem exists_near (hFresh : ExistsFresh) (B : Box q q') (hs : Sizes s (p ^ n) q q') (hp : 7 ≤ p) {j : ℕ}
    (hj : j < n) {θ : ℝ≥0} {y : UniformVariablePoint W (j + 1)} {y' : UniformVariablePoint W j} (hy : Eqv y) (hy' : Eqv y') {a a' : W.M.F} {e : ℝ}
    (ha : ∀ E, Hat s E (iv B.X) → dist a (y.up n E) ≤ 2 * e) (ha' : ∀ E, Hat s E (iv B.Y) → dist a' (y'.up n E) ≤ 2 * e)
    (hfa : Fix B.X a) (hfa' : Fix B.Y a') {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E)
    (hEX : pr (fun ω => E ω ≠ rs _ (iv B.X6) ω) ≤ s.J⁻¹ ^ 4 / 2) :
    ∃ (g : Ren) (E₂ : NameSampleSpace → ZMod (p ^ n)), variableMap₂ g B.X6 = B.X6 ∧ Unif (pair (variableMap₂ g E) E₂) ∧
      Indep B.Y (pair (variableMap₂ g E) B.X6) ∧ Indep E₂ (pair (variableMap₂ g E) B.X6) ∧
      dist (cQ θ B (a ⊞₂ a')) (cutPt θ y y' (red p (j + 1) ∘ variableMap₂ g E) (red p (j + 1) ∘ E₂)) ≤ 12 * e := by
  have u6 := hs.uniform_pair_shiftedBoxVariable B 6
  obtain ⟨g, hg, hi₁⟩ := hFresh (T := ShiftedBoxVariable B 6) (Z := B.Y) (E := E) u6.indep hE.1
  obtain ⟨H, hH, hHY⟩ := hs.existsUniformApproxResidueSnd B.Y u6.snd
  obtain ⟨g₂, hg₂, hi₂⟩ := hFresh (T := B.Y) (Z := pair (variableMap₂ g E) (ShiftedBoxVariable B 6)) (E := H) hi₁.symm hH.1
  set E₁ := variableMap₂ g E
  set E₂ := variableMap₂ g₂ H
  have iE₂ : Indep E₂ (pair E₁ (ShiftedBoxVariable B 6)) := LocalPeriod.indep_left hi₂ (LocalPeriod.funOf_fst _ _)
  have pair₁₂ : Unif (pair E₁ E₂) :=
    unif_pair_iff.2 ⟨hE.variableMap₃ g, hH.variableMap₃ g₂, (LocalPeriod.indep_right iE₂ (LocalPeriod.funOf_fst _ _)).symm⟩
  have locY := hs.loc_Y B
  have loc6 : Loc (iv (ShiftedBoxVariable B 6)) := u6.fst.1.funOf (funOf_iv' _)
  have h₁ : pr (fun ω => E₁ ω ≠ rs _ (iv (ShiftedBoxVariable B 6)) ω) ≤ s.J⁻¹ ^ 4 / 2 := by
    have := prob_rename_ne_residue hE.1 loc6 g
    rw [show variableMap₂ g (iv (ShiftedBoxVariable B 6)) = iv (variableMap₂ g (ShiftedBoxVariable B 6)) from rfl, show variableMap₂ g (ShiftedBoxVariable B 6) = ShiftedBoxVariable B 6 from hg] at this
    exact this.trans_le hEX
  have h₂ : pr (fun ω => E₂ ω ≠ rs _ (iv B.Y) ω) ≤ 2 * s.J⁻¹ ^ 5 := by
    have := prob_rename_ne_residue hH.1 locY g₂
    rw [show variableMap₂ g₂ (iv B.Y) = iv (variableMap₂ g₂ B.Y) from rfl, hg₂] at this
    exact this.trans_le hHY
  have share := hs.share
  have j0 : 0 ≤ s.J⁻¹ ^ 5 := hs.share_nonneg
  have hat₂ : Hat s E₂ (iv B.Y) := ⟨hH.variableMap₃ g₂, h₂.trans (by linarith)⟩
  have hjn : j + 1 ≤ n := hj
  have ey : Eqv fun F : NameSampleSpace → ZMod (p ^ n) => y (red p (j + 1) ∘ F) := hy.comp (balanced_red hjn)
  have label : ∀ v : Fin 3, dist (B.g (n3 v) • (a ⊞₂ a'))
      (y (ln (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂) ((n3 v : ℤ) - 6)) ⊞₂ y'.up (j + 1) (red p (j + 1) ∘ E₂)) ≤
        4 * e := fun v => by
    set F := ln E₁ E₂ ((n3 v : ℤ) - 6)
    have hF : Hat s F (iv (ShiftedBoxVariable B (n3 v))) := by
      refine ⟨(uniform_pair_linearForm_right pair₁₂ _).fst, ?_⟩
      refine (LocalPeriod.prob_le_add (LocalPeriod.prob_or_le₂ (LocalPeriod.prob_or_le₂ h₁ h₂) (hs.prob_shiftedBoxVariable_wrap_le B le_rfl))
        (hs.prob_shiftedBoxVariable_wrap_le B (threeNodes_le_six v)) fun ω e₁ e₂ => ?_).trans (by linarith)
      simp only [not_or, not_not, rs] at e₁ e₂ ⊢
      simp only [F, ln, e₁.1.1, e₁.1.2, e₁.2, e₂]
      push_cast
      ring
    have back := ha _ (hs.hat_X B hF)
    have hu : Unif (variableMap₂ (B.g (n3 v))⁻¹ F) := hF.1.variableMap₃ _
    rw [← _root_.dist_smul (B.g (n3 v)), ey _ _ hu, renameVar_renameVar_inv] at back
    rw [g_box, hfa' _ (B.shiftCoordSnd _), ← reduction_comp_line hjn]
    have up' : y'.up (j + 1) (red p (j + 1) ∘ E₂) = y'.up n E₂ := by
      simp only [UniformVariablePoint.up]
      congr 1
      funext ω
      exact red_red (Nat.le_succ j) hjn _
    rw [up']
    exact (dist_box _ _ _ _).trans (by linarith [ha' E₂ hat₂])
  have upair : Unif (pair (red p (j + 1) ∘ E₁) (red p (j + 1) ∘ E₂)) := WindowStep.unif_red_pair hjn hjn pair₁₂
  have fixL : ∀ v : Fin 3, Fix (pair B.X B.Y) (B.g (n3 v) • (a ⊞₂ a')) := fun v =>
    fix_g B (fix_box (hfa.mono (LocalPeriod.funOf_fst _ _)) (hfa'.mono (LocalPeriod.funOf_snd _ _))) _
  refine ⟨g, E₂, hg, pair₁₂, hi₁.symm, iE₂, ?_⟩
  have lip := cutFiberAtSix_lip hp (B.unif hs.two hs.two').1 upair.1 fixL (fix_label hy hy' upair) θ
  simp only [Fin.sum_univ_three] at lip
  exact lip.trans (by linarith [label 0, label 1, label 2])

end Prime
end LiftCut
open LiftCut

theorem liftCut_of (hPrimeNumbers : PrimeNumbers) (hScaleNumbers : ScaleNumbers) (hExistsFresh : ExistsFresh)
    (hProjectionInBall : ProjectionInBall) : LiftCut := by
  intro K A d C n acc s hn h10 hC 𝒮 k j B θ v v' R D ς e y y₄ y' hA adm hk hk' hj hθ hv hv' hR hD he heqv hcut
    hX hY
  obtain ⟨C₁, rfl, box⟩ := AbcNumberFields.LiftsT.op_box (C₀ := 10) hA le_rfl 2 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨C₂, rfl, wrd⟩ := word (n := n) (C₀ := 10) hA le_rfl 2 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨box, wrd, sizes, seven, hl, ht, hJ, small, -, -, pos, anti⟩ := AbcNumberFields.LiftsT.eventually_adm.1
    (box.and <| wrd.and <| (AbcNumberFields.LiftsT.ev_sizes_LocalCut n le_rfl).and <| (AbcNumberFields.LiftsT.ev_seven_le le_rfl).and <|
      (AbcNumberFields.LiftsT.ev_lam_ge 3 (AbcNumberFields.LiftsT.T_num (by norm_num))).and <|
      (AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num))).and <|
      (AbcNumberFields.LiftsT.ev_J 3 8 (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))).and <|
      (AbcNumberFields.LiftsT.eventually_mul_pow_mul_ti_le_atScale 2 0 1 (AbcNumberFields.LiftsT.T_num (by norm_num))).and AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale) s adm.ok
  obtain ⟨-, -, -, -, -, -, szs, hlog⟩ := hScaleNumbers adm
  have hjn : j + 1 ≤ n := hj
  have h1 : 1 ≤ s.lam := by linarith
  have hJ1 : 1 ≤ s.J := by nlinarith [one_le_pow₀ (n := 8) h1]
  have sz : ∀ p : PrimeWindow₂ 10 s.J, Sizes s (((p.1 : ℕ)) ^ n) (s.sz n 10 k) (s.sz n 10 1) := fun p => sizes p 1 k le_rfl (by omega)
  have two := Sc.two_le_sz s n 10 k
  have two' := Sc.two_le_sz s n 10 1
  have uXY := B.unif two two'
  have hat : ∀ p : PrimeWindow₂ 10 s.J, 2 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 / 2 := fun p => by
    linarith [(sz p).share, (sz p).share_nonneg]
  have mono : Monotone fun i => (s.sz n 10 i : ℝ) := monotone_nat_of_le_succ fun i => by
    have := szs i
    have : (1 : ℝ) ≤ s.J ^ 45 := one_le_pow₀ hJ1
    nlinarith [(s.sz n 10 i).cast_nonneg (α := ℝ)]
  have hlog0 : 0 ≤ Real.log (size n s 0) := Real.log_nonneg (by exact_mod_cast (Sc.two_le_sz s n 10 _).trans' one_le_two)
  have ent : Real.log (s.sz n 10 k) + Real.log (s.sz n 10 1) ≤ AbcNumberFields.LiftsT.tt s ^ 2 := by
    have l₁ := Real.log_le_log (by show (0 : ℝ) < s.sz n 10 k; exact_mod_cast (show 0 < s.sz n 10 k by omega)) (mono (show k ≤ 3 * n + 51 - 0 by omega))
    have l₂ := Real.log_le_log (by show (0 : ℝ) < s.sz n 10 1; exact_mod_cast (show 0 < s.sz n 10 1 by omega)) (mono (show 1 ≤ 3 * n + 51 - 0 by omega))
    have : (1 : ℝ) ≤ n := by exact_mod_cast adm.order
    nlinarith
  have cen : ∀ p : PrimeWindow₂ 10 s.J, ∃ a : (𝒮 p).W.M.F, Fix B.X a ∧ ((∀ E, Hat s E (iv B.X) →
      dist (A.reduceFiltration p.1 v) ((𝒮 p).inc ((y p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v) ((𝒮 p).inc a) ≤ e) := fun p => by
    obtain ⟨E₀, hE₀, hpr⟩ := (sz p).fit B.X uXY.fst
    exact exists_center hProjectionInBall (𝒮 p) uXY.fst hjn (heqv p).1 ⟨hE₀, hpr.trans (by linarith [(sz p).share, (sz p).share_nonneg])⟩ _ e
  have cen' : ∀ p : PrimeWindow₂ 10 s.J, ∃ a : (𝒮 p).W.M.F, Fix B.Y a ∧ ((∀ E, Hat s E (iv B.Y) →
      dist (A.reduceFiltration p.1 v') ((𝒮 p).inc ((y' p).up n E)) ≤ e) → dist (A.reduceFiltration p.1 v') ((𝒮 p).inc a) ≤ e) := fun p => by
    obtain ⟨E₀, hE₀, hpr⟩ := (sz p).existsUniformApproxResidueSnd B.Y uXY.snd
    exact exists_center hProjectionInBall (𝒮 p) uXY.snd hj.le (heqv p).2 ⟨hE₀, hpr.trans (by linarith [(sz p).share, (sz p).share_nonneg])⟩ _ e
  choose a fa na using cen
  choose a' fa' na' using cen'
  have fz : ∀ p, Fix (pair B.X B.Y) (a p ⊞₂ a' p) := fun p =>
    fix_box ((fa p).mono (LocalPeriod.funOf_fst _ _)) ((fa' p).mono (LocalPeriod.funOf_snd _ _))
  have l2 : 9 ≤ s.lam ^ 2 := by nlinarith
  have J3 : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  obtain ⟨z, ratz, -, nearz⟩ := box v v' R R D D hv hv' (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨w, ratw, mostw⟩ := wrd 𝒮 B z _ _ (fun p => a p ⊞₂ a' p) θ two two' ent ratz (by nlinarith)
    (by rw [show 3 * 2 + 2 = 8 from rfl]; linarith) fz hθ
  have lt := one_le_pow₀ (n := 2) ht
  have l9 : s.lam ^ 9 ≤ s.lam ^ 255 := pow_le_pow_right₀ h1 (by norm_num)
  refine ⟨B.g 6 • w, fun p => prZ B.X6 (cQ θ B (a p ⊞₂ a' p)), (ratw.g hA _).mono (by nlinarith [mul_le_mul hl lt (by norm_num) (by linarith)])
    (by rw [show 3 * 2 + 2 = 8 from rfl, show 36 * 2 + 183 = 255 from rfl]; nlinarith [pow_succ s.lam 8, mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) 8)]), fun p => fix_fixedProj_apply _ _, (((nearz.and mostw).and hX).and hY).mono
    (by rw [pow_zero, mul_one] at small; linarith) fun p ⟨⟨⟨hz, hw⟩, hx⟩, hy⟩ => ?_⟩
  have τ2 : s.ti 2 ≤ 1 := by simpa [Sc.ti] using anti (Nat.zero_le 2)
  have dz : dist (A.reduceFiltration p.1 z) ((𝒮 p).inc (a p ⊞₂ a' p)) ≤ 2 * e + 1 := by
    rw [Site.inc_box]
    linarith [dist_triangle (A.reduceFiltration p.1 z) (A.reduceFiltration p.1 v ⊞₂ A.reduceFiltration p.1 v') ((𝒮 p).inc (a p) ⊞₂ (𝒮 p).inc (a' p)),
      dist_box (A.reduceFiltration p.1 v) (A.reduceFiltration p.1 v') ((𝒮 p).inc (a p)) ((𝒮 p).inc (a' p)), na p hx, na' p hy]
  have hy4 := (hcut p)
  have ba : ∀ E, Hat s E (iv B.X) → dist (a p) ((y p).up n E) ≤ 2 * e := fun E hE => by
    rw [← Site.inc_dist (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).inc (a p)) ((𝒮 p).inc ((y p).up n E)) (A.reduceFiltration p.1 v), hx E hE, na p hx,
      dist_comm (A.reduceFiltration p.1 v) ((𝒮 p).inc (a p))]
  have ba' : ∀ E, Hat s E (iv B.Y) → dist (a' p) ((y' p).up n E) ≤ 2 * e := fun E hE => by
    rw [← Site.inc_dist (𝒮 p)]
    linarith [dist_triangle_left ((𝒮 p).inc (a' p)) ((𝒮 p).inc ((y' p).up n E)) (A.reduceFiltration p.1 v'), hy E hE, na' p hy,
      dist_comm (A.reduceFiltration p.1 v') ((𝒮 p).inc (a' p))]
  have near := fun E : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n) => exists_near (E := E) hExistsFresh B (sz p) (seven p) hj (θ := θ) (heqv p).1 (heqv p).2 ba ba' (fa p) (fa' p)
  refine ⟨?_, fun E' E₂' hE' => ?_, fun E hE hpr => ?_⟩
  · rw [reduction_smul]
    exact hw.1.trans (by linarith)
  · obtain ⟨E₀, hE₀, hpr⟩ := (sz p).fit (ShiftedBoxVariable B 6) ((sz p).uniform_pair_shiftedBoxVariable B 6).fst
    obtain ⟨g, E₂, -, upair, -, -, hn⟩ := near E₀ hE₀ (hpr.trans (hat p))
    obtain ⟨h, rfl, rfl⟩ := Unif.conj_pair (WindowStep.unif_red_pair hjn hjn upair) hE'
    rw [← g_cutPt (seven p) θ (heqv p).1 (heqv p).2 (WindowStep.unif_red_pair hjn hjn upair), (projInvariant_smul _ _).1]
    linarith [norm_invariantProj_le (cutPt θ (y p) (y' p) (red (p.1 : ℕ) (j + 1) ∘ variableMap₂ g E₀) (red (p.1 : ℕ) (j + 1) ∘ E₂))
      (cQ θ B (a p ⊞₂ a' p)), dist_comm (cutPt θ (y p) (y' p) (red (p.1 : ℕ) (j + 1) ∘ variableMap₂ g E₀) (red (p.1 : ℕ) (j + 1) ∘ E₂))
      (cQ θ B (a p ⊞₂ a' p)), hw.2]
  · obtain ⟨g, E₂, hg, upair, iY, iE₂, hn⟩ := near E hE hpr
    have uR := WindowStep.unif_red_pair hjn hjn upair
    have hu : Fix (pair B.Y (ShiftedBoxVariable B 6)) (cQ θ B (a p ⊞₂ a' p)) := by
      have : Fix (CoordinateRestriction₂ B.I) (cQ θ B (a p ⊞₂ a' p)) := by
        rw [Lift.shadow_eq_fixedProj B two two' (seven p) θ (fz p)]
        exact fix_fixedProj_apply _ _
      exact this.mono (LocalPeriod.funOf_trans (B.funOf_coordinateRestriction₃ two two').2 (funOf_X B 6))
    have hc := (cutFiberAtSix_fix (seven p) uR.1 (fix_label (heqv p).1 (heqv p).2 uR) θ).mono
      (LocalPeriod.funOf_pair (LocalPeriod.funOf_snd _ _) (LocalPeriod.funOf_fst _ _))
    have com₁ := fixedProj_eq_of_fix_pair iY (LocalPeriod.funOf_snd _ _) hu
    have com₂ := fixedProj_eq_of_fix_pair (E := red (p.1 : ℕ) (j + 1) ∘ variableMap₂ g E) (V := red (p.1 : ℕ) (j + 1) ∘ E₂) (LocalPeriod.indep_left iE₂ fun ω ω' h => congrArg (red (p.1 : ℕ) (j + 1)) h)
      (fun ω ω' h => congrArg (red (p.1 : ℕ) (j + 1)) (congrArg Prod.fst h)) hc
    have e4 : Eqv fun F : NameSampleSpace → ZMod ((p.1 : ℕ) ^ n) => y₄ p (red (p.1 : ℕ) (j + 1) ∘ F) := (hcut p).1.comp (balanced_red hjn)
    have key : dist (prZ B.X6 (cQ θ B (a p ⊞₂ a' p))) (y₄ p (red (p.1 : ℕ) (j + 1) ∘ variableMap₂ g E)) ≤ 12 * e := by
      rw [(hcut p).2 _ _ uR, ← com₁, cutPt, ← com₂]
      exact (fixedProj_lipschitz _ _ _).trans hn
    rw [← _root_.dist_smul g, fix_fixedProj_apply _ _ g hg]
    exact (e4 g E hE).symm ▸ key
end AbcNumberFields.E.LiftsP
