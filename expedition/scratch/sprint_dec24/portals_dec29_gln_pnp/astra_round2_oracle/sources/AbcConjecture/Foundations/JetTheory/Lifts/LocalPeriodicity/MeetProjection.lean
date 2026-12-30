module

public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.Sizes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LocalPeriod
open HCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : Num s n C₀ p)

omit [NeZero p] in
theorem proj_box_eq_meet {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (NameSampleSpace → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : NameSampleSpace → Γ} {Q : NameSampleSpace → Δ} (hu : Unif (pair E Q)) (hL : Unif L) (hi : Indep (pair E Q) L) :
    prZ L (y (fun ω => E ω - L ω) ⊞₂ l • FZ W (pair E Q)) = meet W l y L := by
  obtain ⟨uE, uQ, iEQ⟩ := unif_pair_iff.1 hu
  have iQ : Indep Q (pair E L) := (indep_third hi.symm iEQ).mono (funOf_refl _) (by fun_of)
  obtain ⟨uD, iD⟩ := shift_sub uE (indep_left hi (funOf_fst _ _)) (funOf_refl L)
  have fy : Fix (pair E L) (y fun ω => E ω - L ω) := (hy.fix uD).mono (by fun_of)
  have fE : Fix (pair E L) (l • FZ W E) := fix_of_eqv equivariant_varFiltration uE (funOf_fst _ _) l
  have nQ := (inInvariantPolarCone_variableFiltration (W := W) uQ.1).smul l
  have fQ : Fix Q (l • FZ W Q) := fix_smul (fix_varFiltration uQ.1) l
  rw [(varFiltration_pair iEQ).1, smul_box, box_comm (l • FZ W E), ← box_swap iQ nQ fQ fy fE,
    proj_box_eq_of_indep iQ (funOf_snd _ _) nQ fQ (fix_box fy fE), meet_eq hy l (unif_pair hL uD iD.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem dist_varFiltration_residue_quotient_le {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : NameSampleSpace → ZMod q} {E : NameSampleSpace → ZMod m}
    {Q : NameSampleSpace → Fin (q / m)} (hX : Loc X) (hu : Loc (pair E Q))
    (hpr : pr (fun ω => iv X ω ≠ iv E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (FZ W X) (FZ W (pair E Q)) ≤ 2 * kap s := by
  have back : FunOf (pair E Q) fun ω => iv E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have eE : E ω = E ω' := by simpa [cast_intVal] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [iv, eE, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext eE (Fin.ext e)
  have forth : FunOf (fun ω => iv E ω + m * (Q ω : ℕ)) (pair E Q) := by fun_of
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : NameSampleSpace → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [varFiltration_congr (funOf_intVal X) (by fun_of : FunOf (iv X) X), varFiltration_congr back forth]
  refine dist_varFiltration_le_of_prob_ne_le h.two_le_J (hX.funOf (by fun_of)) (hu.funOf forth) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pair E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem five {T : Tower W n s.lam s.eta} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (hPq : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hρ' : ρ ≤ s.lam)
    {X' : NameSampleSpace → ZMod q} {V : NameSampleSpace → ℤ} (hX : Unif X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmq : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : NameSampleSpace → ZMod (p ^ n)} (uX₀ : Unif X₀)
    (nX₀ : pr (fun ω => X₀ ω ≠ rs _ (iv X') ω) ≤ 2 * s.J⁻¹ ^ 5) (uL₀ : Unif L₀)
    (nL₀ : pr (fun ω => L₀ ω ≠ rs _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, Hat s E₀ (iv X') ∧ ∀ E, Hat s E V →
      dist (prZ V (ρ • T.q j E₀ ⊞₂ s.lN • FZ W (sh X' V))) (s.lN • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨s5, s4⟩ := h.share 4
  obtain ⟨s4', s3⟩ := h.share 3
  obtain ⟨L, uL, iL, nL⟩ := exists_hat_indep (V := rs (p ^ n) V) hi.symm (by fun_of) uL₀
  obtain ⟨E₀, uE₀, iE₀, nE₀⟩ := exists_hat_indep (V := rs (p ^ n) (iv X')) iL.symm (by fun_of) uX₀
  replace nL := nL.trans nL₀
  replace nE₀ := nE₀.trans nX₀
  refine ⟨E₀, ⟨uE₀, nE₀.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨uW, iW⟩ := shift_sh hX iL.symm (funOf_snd _ _)
  obtain ⟨E'', Q, uEQ, iEQ, split⟩ := exists_split hle uW iW
  replace split := split.trans (by exact_mod_cast hPq)
  have wrap := (prob_wrap_le hX hi hm).trans hmq
  have uE'' := (unif_pair_iff.1 uEQ).1
  have uD := (shift_sub uE'' (iEQ.mono (funOf_fst _ _) (funOf_fst _ _)) (funOf_refl L)).1
  have nD : pr (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (prob_le_add (prob_or_le₂ nE₀ nL) (prob_or_le₂ split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, rs] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, cast_intVal] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have isNormalPoint₂ := T.q_normalPoint j hj
  have dq := near h.two_le_J h.log_card_P isNormalPoint₂.eqv (le_iff.1 (T.q_le j hj)) uE₀ uD nD
  have dF := dist_varFiltration_residue_quotient_le (W := W) h hq uW.1 uEQ.1 (split.trans (by linarith))
  have dG := near h.two_le_J h.log_card_P (T.GIsNormalPoint (j + 1) hj).eqv (leUpToDist_zero_of_le (T.G_le (j + 1) hj)) uL hE.1
    ((prob_le_add nL hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.lN • FZ W (sh X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.lN • FZ W (pair E'' Q) with hu'
  have e₁ : prZ (pair L V) u = prZ V u := proj_eq_proj_of_funOf_of_fix_pair iE₀ (funOf_snd _ _)
    (fix_box (fix_of_eqv isNormalPoint₂.eqv uE₀ (by fun_of) ρ) (fix_of_eqv equivariant_varFiltration uW (by fun_of) _))
  have e₂ : prZ (pair L V) u' = prZ L u' := proj_eq_proj_of_funOf_of_fix_pair iEQ (funOf_fst _ _)
    (fix_box (fix_of_eqv isNormalPoint₂.eqv uD (by fun_of) ρ) (fix_of_eqv equivariant_varFiltration uEQ (funOf_fst _ _) _))
  have e₃ : prZ L u' = meet W s.lN (fun E' => ρ • T.q j E') L :=
    proj_box_eq_meet (eqv_smul isNormalPoint₂.eqv ρ) s.lN uEQ uL (indep_right iEQ (funOf_fst _ _))
  have J4 := Real.le_sqrt_of_sq_le (T.meet_near j hj ρ hρ L uL).2
  have duu : dist u u' ≤ 2 := by
    refine (dist_box _ _ _ _).trans ?_
    rw [HCone.dist_smul, HCone.dist_smul, h.coe_lamNNReal]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * kap s) := by
      refine mul_le_mul hρ' (dq.trans ?_) dist_nonneg h.lam_pos.le
      have := h.hi_mem.2
      have := kap_nonneg s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left dF h.lam_pos.le
    nlinarith [h.kap_le, h.kap_weight (ϱ := s.lam) (by linarith [h.lam_pos]), kap_nonneg s, h.lam_pos]
  have dG' : dist (s.lN • T.G (j + 1) L) (s.lN • T.G (j + 1) E) ≤ 1 := by
    rw [HCone.dist_smul, h.coe_lamNNReal]
    refine (mul_le_mul_of_nonneg_left dG h.lam_pos.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.kap_weight (ϱ := s.lam) (by linarith [h.lam_pos])
  have lip := (lipschitz_dist_fixedProj_fixedProj_le (pair L V) u u').trans duu
  rw [e₁, e₂, e₃] at lip
  linarith [dist_triangle4 (prZ V u) (meet W s.lN (fun E' => ρ • T.q j E') L) (s.lN • T.G (j + 1) L)
    (s.lN • T.G (j + 1) E), show dist (meet W s.lN (fun E' => ρ • T.q j E') L) (s.lN • T.G (j + 1) L) ≤ _ from J4]

theorem dbl {x x' : (NameSampleSpace → ZMod (p ^ n)) → W.M.F} {X Y : NameSampleSpace → ℤ} {Q : ℤ} {E' L₀ : NameSampleSpace → ZMod (p ^ n)} (hx : IsNormalPoint x)
    (hx' : IsNormalPoint x') (le : ShiftLe x (FZ W)) (uL₀ : Unif L₀)
    (nL₀ : pr (fun ω => L₀ ω ≠ rs _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (uE' : Unif E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (nE' : pr (fun ω => E' ω ≠ rs _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, Unif (pair E₁ E₂) ∧ pr (fun ω => E₁ ω ≠ rs _ X ω ∨ E₂ ω ≠ rs _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, Hat s E (fun ω => X ω + Q * Y ω) →
        dist (prZ (fun ω => X ω + Q * Y ω) (x (ln E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * kap s := by
  obtain ⟨s5, s4⟩ := h.share 4
  obtain ⟨s4', s3⟩ := h.share 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fV : FunOf (rs (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, uL, iL, nL⟩ := exists_hat_indep hi.symm fV uL₀
  replace nL := nL.trans nL₀
  obtain ⟨u₁, i₁⟩ := shift_sub (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) uL (indep_left iL (funOf_fst _ _))
    (by fun_of)
  refine ⟨_, E', unif_pair u₁ uE' i₁, ?_, fun E hE => ?_⟩
  · refine (prob_le_add nL nE' fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, rs, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show ln (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [ln], box_comm,
    proj_box_eq_of_indep iL.symm (funOf_snd _ _) (hx'.inN _ uE') (hx'.eqv.fix uE') ((hx.eqv.fix uL).mono (funOf_fst _ _))]
  have d₁ := dist_self_proj_le_of_mostly_funOf h.two_le_J h.log_card_P hx.eqv (leUpToDist_zero_of_le le) uL hi.2.1 fV nL (by linarith)
  have d₂ := near h.two_le_J h.log_card_P hx.eqv (leUpToDist_zero_of_le le) uL hE.1
    ((prob_le_add nL hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (prZ V (x L)) (x E) (x L)]

end AbcFoundations.JetTheory.LocalPeriod
