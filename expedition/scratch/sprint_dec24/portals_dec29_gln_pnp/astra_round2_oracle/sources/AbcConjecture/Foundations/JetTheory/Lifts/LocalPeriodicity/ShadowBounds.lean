module

public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.ProjectedShadow

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
open HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj

theorem high {lam η : ℝ} {T : Tower W n lam η} {yh : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : LeUpToDist δ₁ yh fun E => lam.toNNReal • FZ W E)
    (per : ∀ E E', Unif (pair E E') → dist (c • T.G j E' ⊞₂ yh (ln E E' p)) (c • T.G j E' ⊞₂ yh E) ≤ δ₂)
    (hD : ∀ E E' : NameSampleSpace → ZMod (p ^ n), Unif E → Unif E' → nrm (lam.toNNReal • FZ W E ⊞₂ c • T.G j E') ≤ D)
    (hν : ∀ E, Unif E → nrm (pr0 (yh E)) ≤ ν) :
    LeUpToDist (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨uE, uE₀, iE⟩ := unif_pair_iff.1 hu
  obtain ⟨E₀', uE₀', iE₀'⟩ := exists_indep (ZMod (p ^ n)) hu.1
  obtain ⟨E', uE', iE'⟩ := exists_indep (ZMod (p ^ n)) (hu.1.pair uE₀'.1)
  have i₀ : Indep E₀ E₀' := (indep_right iE₀' (funOf_snd _ _)).symm
  have fL : ∀ A B : NameSampleSpace → ZMod (p ^ n), FunOf (ln A B p) (pair A B) := fun A B => by unfold ln; fun_of
  obtain ⟨uL₀, iL₀⟩ : Unif (ln E₀ E₀' p) ∧ Indep (ln E₀ E₀' p) E₀' := shift uE₀ i₀ (by fun_of)
  set l := lam.toNNReal
  have isNormalPoint₂ := T.GIsNormalPoint j hj.le
  have nG : ∀ {L}, Unif L → InInvariantPolarCone (c • T.G j L) := fun hL => (isNormalPoint₂.inN _ hL).smul c
  have fG : ∀ {L}, Unif L → Fix L (c • T.G j L) := fun hL => fix_of_eqv isNormalPoint₂.eqv hL (funOf_refl _) c
  have fF : Fix (ln E₀ E₀' p) (l • FZ W (ln E₀ E₀' p)) := fix_smul (fix_varFiltration uL₀.1) l
  set x := l • FZ W (ln E₀ E₀' p) ⊞₂ c • T.G j E₀' with hx
  have fx : Fix (pair E₀ E₀') x := fix_box (fF.mono (fL _ _)) ((fG uE₀').mono (funOf_snd _ _))
  have nx : InInvariantPolarCone x := (N_box_var iL₀ ((inInvariantPolarCone_variableFiltration uL₀.1).smul l) fF (fG uE₀')).2 (nG uE₀')
  have J5 : prZ E₀ x = l • T.f j E₀ := T.prZ_line j hj c hc E₀ E₀' (unif_pair uE₀ uE₀' i₀)
  have step : ∀ {A A' : NameSampleSpace → ZMod (p ^ n)}, Unif A → Unif A' → Indep A (pair E₀ E₀') →
      Indep A' (pair (pair A E₀) E₀') →
      dist (prZ (pair E₀ A) ((c • T.G j A' ⊞₂ yh A) ⊞₂ x)) (yh A ⊞₂ l • T.f j E₀) ≤ √(2 * D * ν) ∧
      (c • T.G j A' ⊞₂ yh (ln A A' p)) ⊞₂ x =
        (c • T.G j A' ⊞₂ c • T.G j E₀') ⊞₂ (yh (ln A A' p) ⊞₂ l • FZ W (ln E₀ E₀' p)) ∧
      Unif (pair (ln A A' p) (ln E₀ E₀' p)) := fun {A A'} uA uA' iA iA' => by
    have fy : Fix (pair (pair A E₀) E₀') (yh A) := (hy.fix uA).mono (by fun_of)
    have fx' : Fix (pair (pair A E₀) E₀') x := fx.mono (by fun_of)
    obtain ⟨uL, iL⟩ : Unif (pair (ln A A' p) (ln E₀ E₀' p)) ∧ Indep (pair (ln A A' p) (ln E₀ E₀' p)) (pair A' E₀') :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * E₀' ω))
        (unif_pair uA uE₀ (indep_right iA (funOf_fst _ _))) (iA'.assoc (iA.assoc i₀).1).2 (by fun_of)
    refine ⟨?_, ?_, uL⟩
    · rw [← (N_cancel_var iA' (nG uA') (fG uA') fy fx').2,
        proj_box_eq_of_indep iA' (by fun_of) (nG uA') (fG uA') (fix_box fy fx'), box_comm (yh A), box_comm (yh A), ← J5]
      have := dist_proj_pair_box_le_sqrt iA.symm (funOf_fst _ _) (funOf_refl A) fx (hy.fix uA) nx
        (J5 ▸ ((T.f_normalPoint j hj).inN _ uE₀).smul l) (hD _ _ uL₀ uE₀') ((fixedProj_eq_self (hy.fix uA)).symm ▸ hν A uA)
      rwa [fixedProj_eq_self (hy.fix uA)] at this
    · rw [hx, box_comm (l • FZ W _)]
      exact (N_prod_var iL.symm (nG uA') (nG uE₀')
        ((N_box_var (indep_right iA' (funOf_snd _ _)) (nG uA') (fG uA') (fG uE₀')).2 (nG uE₀'))
        ((fG uA').mono (funOf_fst _ _)) ((fG uE₀').mono (funOf_snd _ _))
        ((hy.fix (unif_pair_iff.1 uL).1).mono (funOf_fst _ _)) (fF.mono (funOf_snd _ _))).2.2
  have iE₁ : Indep E (pair E₀ E₀') := ((indep_right iE₀' (by fun_of : FunOf (pair E₀ E) (pair E E₀))).assoc
    iE.symm).1.symm.mono (funOf_refl _) (by fun_of)
  obtain ⟨uA, iA⟩ := shift uE iE₁ (funOf_fst _ _)
  obtain ⟨uA', iA'⟩ := shift uE' iE' (funOf_snd _ _)
  obtain ⟨a₀, b₀, uL⟩ := step uE uE' iE₁ iE'
  obtain ⟨a₁, b₁, -⟩ := step uA uA' iA (indep_right iA' (by fun_of))
  have per₀ := (dist_box_right _ _ x).trans (per E E' (unif_pair uE uE' (indep_right iE' (by fun_of)).symm))
  have per₁ := (dist_box_right _ _ x).trans (per _ _ (unif_pair uA uA' (indep_right iA' (by fun_of)).symm))
  have flat := T.G_flat j hj.le _ _ (unif_pair uE' uE₀' (indep_right iE' (funOf_snd _ _)))
  rw [b₀] at per₀
  rw [b₁, ← smul_box, flat, smul_box, show ln (fun ω => E ω + E₀ ω) (fun ω => E' ω + E₀' ω) p =
    fun ω => ln E E' p ω + ln E₀ E₀' p ω from funext fun ω => by simp only [ln]; ring] at per₁
  have mid := (dist_box_left (c • T.G j E' ⊞₂ c • T.G j E₀') _ _).trans (up _ _ uL)
  have moved := (lipschitz_dist_fixedProj_fixedProj_le (pair E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le per₁) mid) per₀))
  have part : FunOf (pair E₀ E) (pair E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [proj_congr_of_funOf (Z' := pair E₀ E) (by fun_of) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ moved) a₀).trans_eq (by ring))

variable {s : Sc} {C₀ : ℕ} (h : Num s n C₀ p) {T : Tower W n s.lam s.eta} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (NameSampleSpace → ZMod q) → W.M.F} (hS : Sh T j δ yo) {ρ : ℝ≥0}
include h hS

theorem low (hPq : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : NameSampleSpace → ZMod (p ^ n), Unif E → Unif E' → nrm (ρ • T.q j E ⊞₂ s.lN • FZ W E') ≤ D)
    (hν : ∀ E : NameSampleSpace → ZMod (p ^ n), Unif E → nrm (pr0 (projectedShadow s.lN ρ yo E)) ≤ ν) :
    LeUpToDist (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lN • T.G (j + 1) E) (projectedShadow s.lN ρ yo) :=
    fun E' E hu => by
  obtain ⟨uE', uE, iE⟩ := unif_pair_iff.1 hu
  obtain ⟨X, uX, iX⟩ := exists_indep (ZMod q) hu.1
  have pXE := unif_pair uX uE (indep_right iX (funOf_snd _ _))
  obtain ⟨B, uB, iB⟩ := exists_indep (ZMod (p ^ n)) (uE'.1.pair pXE.1)
  have isNormalPoint₂ := T.q_normalPoint j hj
  have uW := unif_sub pXE
  set Wv := sh X fun ω => -iv E ω with hWv
  have fW : FunOf Wv (pair X E) := by rw [hWv]; fun_of
  have step : ∀ {B₁ A : NameSampleSpace → ZMod (p ^ n)}, Unif (pair B₁ A) → Indep (pair B₁ A) (pair X E) →
      dist (prZ (pair A E) ((ρ • T.q j B₁ ⊞₂ s.lN • FZ W fun ω => A ω + B₁ ω) ⊞₂ uu s.lN ρ yo X E))
        (s.lN • T.G (j + 1) A ⊞₂ projectedShadow s.lN ρ yo E) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (ρ • T.q j B₁ ⊞₂ s.lN • FZ W fun ω => A ω + B₁ ω) ⊞₂ uu s.lN ρ yo X E =
        ρ • (T.q j B₁ ⊞₂ yo Wv) ⊞₂ s.lN • FZ W (pair (fun ω => A ω + B₁ ω) X) := fun {B₁ A} uBA iBA => by
    obtain ⟨uB₁, uA, i₁⟩ := unif_pair_iff.1 uBA
    obtain ⟨uS, iS⟩ := shift uA i₁.symm (funOf_refl B₁)
    have nq := (isNormalPoint₂.inN _ uB₁).smul ρ
    have nF := (inInvariantPolarCone_variableFiltration (W := W) uS.1).smul s.lN
    have fq : Fix (pair B₁ A) (ρ • T.q j B₁) := fix_of_eqv isNormalPoint₂.eqv uB₁ (funOf_fst _ _) ρ
    have fF : Fix (pair B₁ A) (s.lN • FZ W fun ω => A ω + B₁ ω) := fix_of_eqv equivariant_varFiltration uS (by fun_of) _
    have nx := (N_box_var iS.symm nq (fix_of_eqv isNormalPoint₂.eqv uB₁ (funOf_refl _) ρ) (fix_smul (fix_varFiltration uS.1) s.lN)).2 nF
    constructor
    · have e := meet_eq (eqv_smul isNormalPoint₂.eqv ρ) s.lN (unif_pair uA uB₁ i₁.symm)
      obtain ⟨n₄, d₄⟩ := T.meet_near j hj ρ hρ A uA
      have e' := projectedShadow_eq s.lN ρ hS.eqv pXE
      have := dist_proj_pair_box_le_sqrt iBA (funOf_snd _ _) (funOf_snd _ _) (fix_box fq fF) (fix_shadowPoint s.lN ρ hS.eqv pXE) nx (e ▸ n₄)
        (hD _ _ uB₁ uS) (e' ▸ hν E uE)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((dist_box_right _ _ _).trans (Real.le_sqrt_of_sq_le d₄)))
    · rw [uu, ← (N_prod_var iBA nq nF nx fq fF (fix_of_eqv hS.eqv uW fW ρ)
        (fix_of_eqv equivariant_varFiltration uX (funOf_fst _ _) _)).2.2, (varFiltration_pair (iBA.mono (by fun_of) (funOf_fst _ _))).1, smul_box,
        smul_box]
  have i₀ : Indep (pair B E') (pair X E) := (iB.assoc (iX.assoc iE).2).1
  have u₀ := unif_pair uB uE' (indep_right iB (funOf_fst _ _))
  obtain ⟨u₁, i₁⟩ : Unif (pair (fun ω => B ω + (rs _ (iv X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pair (fun ω => B ω + (rs _ (iv X) ω - E ω)) fun ω => E' ω + E ω) (pair X E) :=
    shift (f := fun ω => (rs _ (iv X) ω - E ω, E ω)) u₀ i₀ (by fun_of)
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have same : FZ W (pair (fun ω => (E' ω + E ω) + (B ω + (rs _ (iv X) ω - E ω))) X) =
      FZ W (pair (fun ω => E' ω + B ω) X) := by
    refine varFiltration_congr (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pair, Prod.mk.injEq, rs, iv] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : FunOf (pair E' E) (pair (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have iBW : Indep B Wv := indep_right iB (funOf_trans fW (funOf_snd _ _))
  have dn := hS.dn Wv uW B uB iBW
  have wrap := (prob_wrap_le uX (V := fun ω => -iv E ω) (indep_right iX (by fun_of)) (m := (p : ℝ) ^ n)
    fun ω => by simpa using abs_intVal_le E ω).trans hPq
  have dq := near h.two_le_J h.log_card_P isNormalPoint₂.eqv (le_iff.1 (T.q_le j hj)) (unif_pair_iff.1 u₁).1
    (shift (f := fun ω => ((Wv ω).val : ZMod (p ^ n))) uB iBW (by fun_of)).1
    ((prob_mono₃ fun ω hne hw => hne (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, cast_intVal] at this
      rw [rs, sub_eq_add_neg, ← this, iv, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.share 3, h.share 4])))
  have moved : dist (ρ • (T.q j (fun ω => B ω + (rs _ (iv X) ω - E ω)) ⊞₂ yo Wv) ⊞₂
      s.lN • FZ W (pair (fun ω => E' ω + B ω) X))
      (ρ • (T.q j B ⊞₂ yo Wv) ⊞₂ s.lN • FZ W (pair (fun ω => E' ω + B ω) X)) ≤ ρ * (δ + 1) := by
    refine (dist_box_right _ _ _).trans ?_
    rw [HCone.dist_smul]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((dist_box_right _ _ _).trans dq) dn).trans ?_)) ρ.coe_nonneg
    linarith [h.kap_weight h.hi_mem.2]
  rw [b₀] at a₀
  rw [b₁, same, proj_congr_of_funOf (Z' := pair E' E) (by fun_of) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((lipschitz_dist_fixedProj_fixedProj_le _ _ _).trans moved)) a₀).trans_eq (by ring))

theorem projectedShadow_near (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : ShiftPeriodic T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : NameSampleSpace → ZMod q} {X' : NameSampleSpace → ZMod q'} {E : NameSampleSpace → ZMod (p ^ n)}
    (uX : Unif X) (uE : Unif E) (hi : Indep X (pair E X')) (hat : pr (fun ω => E ω ≠ rs _ (iv X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (prZ X' (ρ • yo X ⊞₂ s.lN • FZ W (sh X (iv X')))) (projectedShadow s.lN ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨uW, iW⟩ := shift_sh (V := iv X') uX hi (by fun_of)
  have pWE := unif_pair uW uE (indep_right iW (funOf_fst _ _))
  have fX : FunOf X (pair (sh X (iv X')) X') := fun ω ω' e => by
    simp only [pair, Prod.mk.injEq, sh, iv] at e
    simpa [e.2] using e.1
  rw [projectedShadow_eq s.lN ρ hS.eqv pWE, ← proj_eq_proj_of_funOf_of_fix_pair iW (funOf_fst _ _) (fix_shadowPoint s.lN ρ hS.eqv pWE),
    ← proj_eq_proj_of_funOf_of_fix_pair iW (funOf_snd _ _) (fix_box (fix_of_eqv hS.eqv uX fX ρ) (fix_of_eqv equivariant_varFiltration uW (funOf_fst _ _) _))]
  refine (lipschitz_dist_fixedProj_fixedProj_le _ _ _).trans ((dist_box_right _ _ _).trans ?_)
  rw [HCone.dist_smul]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : NameSampleSpace → ℤ := fun ω => if E ω = rs _ (iv X') ω then iv X' ω - iv E ω else 0 with hV
  have fV : FunOf V (pair E X') := by rw [hV]; fun_of
  have one := hP.one X V uX (indep_right hi fV) fun ω => by
    have h₁ : (iv E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast intValue_le_modulus E ω
    have h₂ := intValue_le_modulus X' ω
    have h₃ := intValue_nonneg E ω
    have h₄ := intValue_nonneg X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, cast_intVal, e, rs, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := near h.two_le_J hq hS.eqv hS.up (shift_sh uX hi fV).1 (unif_sub pWE)
    ((prob_mono₃ fun ω hne e => hne (by simp only [sh, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (sh (sh X (iv X')) fun ω => -iv E ω)) (yo (sh X V)),
    h.kap_weight h.hi_mem.2]

end AbcFoundations.JetTheory.LocalPeriod
