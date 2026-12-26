/- Reading edition
Proves linear independence of level-four theta functions and uses it with an auxiliary
hypothesis to establish arithmetic compatibility of the associated coordinate forms.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.A.AnalyticPolynomialRelationsAndQuotients
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open MvPolynomial Transcendence.K Transcendence.K.PiIExponential Torsion5 Jacobian2 AnalyticPolynomialRelations
open scoped Matrix
variable {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ}

theorem AnalyticPolynomialRelations.coeff_eq_zero_of_theta_sum_eq_zero (s : CellAssignment W) (c : LayeredIndex (Fin h) 4 → ℂ) (z : ∀ v, ∑ b, c b * scaledTranslatedThetaChar 4 W v b = 0) (b : LayeredIndex (Fin h) 4) : c b = 0 := by
  have z' : ∀ w, ∑ b, c b * Transcendence.K.translateWitt 1 (point2 b) (thetaChar W) w = 0 := fun w => by
    have := z ((((4 : ℕ) : ℝ))⁻¹ • w)
    simp only [scaledTranslatedThetaChar, smul_inv_smul₀ (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)] at this
    exact this
  let χ : LayeredIndex (Fin h) 4 → Multiplicative ((Fin h → ℤ) × (Fin h → ℤ)) →* ℂ := fun b =>
    { toFun := fun l => ex ((2 * sym (point2 b) (localShiftPoint l.toAdd) : ℝ) : ℂ)
      map_one' := by
        have : sym (point2 b) (0 : V (Fin h)) = 0 := by simp [sym]
        rw [toAdd_one, latticePoint_zero, this, mul_zero, Complex.ofReal_zero, ex_zero]
      map_mul' := fun l l' => by rw [toAdd_mul, latticePoint_add, sym_add_right, mul_add, Complex.ofReal_add, ex_add] }
  have inj : Function.Injective χ := fun b b' q => by
    have k : ∀ l, ∃ m : ℤ, sym (point2 b) (localShiftPoint l) - sym (point2 b') (localShiftPoint l) = m := fun l => exists_int_of_ex_two_mul (mul_right_cancel₀ (ex_ne_zero ((2 * sym (point2 b') (localShiftPoint l) : ℝ) : ℂ)) (by
      rw [one_mul, ← ex_add, ← Complex.ofReal_add, ← mul_add, sub_add_cancel]
      exact DFunLike.congr_fun q (Multiplicative.ofAdd l)))
    have f : ∀ (u u' : Fin 4) (m : ℤ), ((u : ℕ) : ℝ) / (4 : ℕ) - ((u' : ℕ) : ℝ) / (4 : ℕ) = m → u = u' := fun u u' m a => by
      have : ((u : ℕ) : ℝ) - (u' : ℕ) = 4 * m := by push_cast at a; linarith
      have : ((u : ℕ) : ℤ) - (u' : ℕ) = 4 * m := by exact_mod_cast this
      omega
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · obtain ⟨m, a⟩ := k (0, Pi.single i 1)
      rw [latticePoint_single_snd] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, sub_zero] at a
      exact f _ _ m a
    · obtain ⟨m, a⟩ := k (Pi.single i 1, 0)
      rw [latticePoint_single_fst] at a
      simp only [sym, dotProduct_single, dotProduct_zero, mul_one, zero_sub, neg_sub_neg] at a
      exact (f _ _ m a).symm
  obtain ⟨w, hw⟩ := (dense_thetaChar_shift_ne_zero s (point2 b)).nonempty
  have a := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom _ ℂ).comp χ inj) (fun b => c b * Transcendence.K.translateWitt 1 (point2 b) (thetaChar W) w) (funext fun l => by
    have q := z' (w + localShiftPoint l.toAdd)
    simp only [translateTheta_add_lattice s] at q
    refine mul_left_cancel₀ (mul_ne_zero (zpow_ne_zero (l.toAdd.1 ⬝ᵥ l.toAdd.2) (neg_ne_zero.2 (one_ne_zero (α := ℂ)))) (ex_ne_zero (-(sym (localShiftPoint l.toAdd) w : ℝ)))) ?_
    rw [Finset.sum_apply, Finset.mul_sum, Pi.zero_apply, mul_zero, ← q]
    refine Finset.sum_congr rfl fun b _ => ?_
    show _ * (c b * Transcendence.K.translateWitt 1 (point2 b) (thetaChar W) w * ex ((2 * sym (point2 b) (localShiftPoint l.toAdd) : ℝ) : ℂ)) = _
    ring) b
  exact (mul_eq_zero.1 a).resolve_right (mul_ne_zero (ex_ne_zero _) (add_comm (point2 b) w ▸ hw))

theorem theta_arithmetic_compatible_forms (exists_torsion_shift_prod_norm_le : CanonicalHeights2.EntireDivisionOfBoundedQuotient) : CanonicalHeights2.ThetaArithmeticCompatibleForms := by
  intro h e W c₀ ε θ hPeriodModel T _ x τ ρ hPeriodPoints
  have s := hPeriodModel.sg
  obtain ⟨π, hπ⟩ := s.exists_differential_equiv_rat
  have hSurjective : ∀ z, ∃ v, remaining_condition W v = z := fun z => hπ ▸ π.surjective z
  have hThetaAnalytic : AnalyticOnNhd ℂ (thetaLevel 4 W) Set.univ :=
    analyticOnNhd_thetaLevel (Ω := fun _ => W) (z := fun u => u) isOpen_univ (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => s) 4
  have hProportional : ∀ a (v : V (Fin h)), ρ a = v → ∃ t : ℂ, t ≠ 0 ∧ scaledTranslatedThetaChar 4 W v = t • (e ∘ x a) := fun a v q => (hPeriodPoints.val a v q).imp fun t k =>
    ⟨fun z => s.thetaTorsion_ne_zero (m := 4) (by decide) (by decide) v (by rw [k, z, zero_smul]), k⟩
  have up : ∀ a (q : Q), ∃ (t : ℂ) (v : V (Fin h)), e ∘ (q • x a) = t • scaledTranslatedThetaChar 4 W v := fun a q => by
    obtain ⟨v, hvEq⟩ := QuotientAddGroup.mk_surjective (ρ a)
    obtain ⟨t, t0, k⟩ := hProportional a v hvEq.symm
    refine ⟨e q * t⁻¹, v, ?_⟩
    rw [k, mul_smul, inv_smul_smul₀ t0]
    exact funext fun i => map_mul e q (x a i)
  have hDenseRange : DenseRange (withTensor : RatCharSpace (Fin h) → V (Fin h)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ))
  have hZeroIff : ∀ P, VanishesToOrder x P ↔ ∀ (t : ℂ) z, eval₂ e (t • thetaLevel 4 W z) P = 0 := fun P => ⟨fun q t z => by
    obtain ⟨v, rfl⟩ := hSurjective z
    have hEvalCont : Continuous fun v => eval₂ e (t • thetaLevel 4 W (remaining_condition W v)) P :=
      (hAnalytic2 e (Y := fun z => t • thetaLevel 4 W z) (fun p _ => (hThetaAnalytic p trivial).const_smul (c := t)) P).continuous.comp (hπ ▸ π.continuous : Continuous (remaining_condition W))
    refine hDenseRange.induction_on v (isClosed_eq hEvalCont continuous_const) fun a => ?_
    obtain ⟨u, -, k⟩ := hProportional _ _ (hPeriodPoints.tor a)
    rw [s.shifted_eq_exp_smul] at k
    rw [(eq_inv_smul_iff₀ (ex_ne_zero _)).2 k, smul_smul, smul_smul]
    exact all e _ P (q _) _, fun q a u => e.injective (by
    obtain ⟨t, v, k⟩ := up a u
    rw [ev, k, s.shifted_eq_exp_smul, smul_smul, q, map_zero])⟩
  refine ⟨fun P P' q => (forall_eval2_smul_eq_zero_or_of_mul_eq_zero e hThetaAnalytic P P' ((hZeroIff _).1 q)).imp (hZeroIff _).2 (hZeroIff _).2, fun P q p => ?_, fun P P' n c nz hc q => ?_⟩
  · obtain ⟨c, rfl⟩ := AnalyticPolynomialRelations.one2 p
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [(map_eq_zero e).1 (coeff_eq_zero_of_theta_sum_eq_zero s (fun b => e (c b)) (fun v => ?_) b), map_zero, zero_mul]
    have := (hZeroIff _).1 q (ex ((4 : ℕ) ^ 2 * (hcLe2 v.1 ⬝ᵥ remaining_condition W v))) (remaining_condition W v)
    rw [← s.shifted_eq_exp_smul, eval₂_sum] at this
    simpa only [eval₂_mul, eval₂_C, eval₂_X] using this
  obtain ⟨d, r, r1, r2⟩ := dense_nonvanishing_and_analytic_quotient e (exists_torsion_shift_prod_norm_le h) hThetaAnalytic P P' n c (fun a => nz ((hZeroIff _).2 a)) hc ((hZeroIff _).1 q)
  obtain ⟨R, hR⟩ : ∃ R : V (Fin h) → ℂ, R = fun v => ex ((4 : ℕ) ^ 2 * (hcLe2 v.1 ⬝ᵥ remaining_condition W v)) * r (remaining_condition W v) := ⟨_, rfl⟩
  have hEvalFactor : ∀ (t : ℂ) v, eval₂ e (t • scaledTranslatedThetaChar 4 W v) P = R v * (t * eval₂ e (t • scaledTranslatedThetaChar 4 W v) P') := fun t v => by
    rw [s.shifted_eq_exp_smul, smul_smul, r2, hR]; ring
  have hRCont : Continuous R := IsHolomorphicAtIdentity.continuous2 (Ω := W) (k := 16) ⟨r, r1, fun v => by rw [hR]; beta_reduce; congr 3; norm_num⟩
  have hRShift : ∀ l v, R (v + localShiftPoint l) = ex ((4 : ℕ) ^ 2 * sym v (localShiftPoint l)) * R v := fun l => by
    have c1 : Continuous fun v : V (Fin h) => ex ((4 : ℕ) ^ 2 * sym v (localShiftPoint l)) := by unfold ex sym dotProduct; fun_prop
    refine congrFun (Continuous.ext_on (d.preimage π.toHomeomorph.isOpenMap) (show Continuous fun v => R (v + localShiftPoint l) by fun_prop) (c1.mul hRCont) fun v m => ?_)
    obtain ⟨t, m⟩ := m
    have m : t * eval₂ e (t • thetaLevel 4 W (remaining_condition W v)) P' ≠ 0 := by rw [← hπ]; exact m
    rw [(eq_inv_smul_iff₀ (ex_ne_zero _)).2 (s.shifted_eq_exp_smul 4 v).symm, smul_smul] at m
    have hExpNeZero := ex_ne_zero ((4 : ℕ) ^ 2 * sym v (localShiftPoint l))
    have t0 := mul_ne_zero (left_ne_zero_of_mul m) (inv_ne_zero (ex_ne_zero ((4 : ℕ) ^ 2 * (hcLe2 v.1 ⬝ᵥ remaining_condition W v))))
    have m' := right_ne_zero_of_mul m
    generalize t * (ex ((4 : ℕ) ^ 2 * (hcLe2 v.1 ⬝ᵥ remaining_condition W v)))⁻¹ = u at t0 m'
    have a := hEvalFactor (u * (ex ((4 : ℕ) ^ 2 * sym v (localShiftPoint l)))⁻¹) (v + localShiftPoint l)
    rw [s.thetaTorsion_add_lattice (by decide), mul_smul, inv_smul_smul₀ hExpNeZero, hEvalFactor, ← mul_assoc, ← mul_assoc, mul_left_inj' m', mul_comm u, ← mul_assoc, mul_left_inj' t0] at a
    show R (v + localShiftPoint l) = _ * R v
    rw [a, mul_comm, inv_mul_cancel_right₀ hExpNeZero]
  have hFourNeZero : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.span_bounded_elements_eq_top (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : remaining_condition W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • remaining_condition W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : hcLe2 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • hcLe2 a.1 := funext fun i => by simp [hcLe2]
      rw [hR]
      beta_reduce
      rw [e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ hFourNeZero, hRShift, ← mul_assoc, ← ex_add, sym_smul_left, sym_smul_left, sym_antisymm a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero, one_mul]) _ _ ?_
      push_cast
      ring
  have hRExpansion : ∀ v, R v = ∑ b, γ b * scaledTranslatedThetaChar 4 W v b := fun v => by
    have := congrFun hγ (((4 : ℕ) : ℝ) • v)
    rw [inv_smul_smul₀ hFourNeZero, Finset.sum_apply] at this
    exact this
  obtain ⟨p, hp⟩ := exists_linear_retraction_of_embedding e
  refine ⟨∑ b, C (p (γ b)) * X b, IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_C_mul_X _ _, fun a u => ?_⟩
  obtain ⟨t, v, k⟩ := up a u
  have g : e (eval (u • x a) P) = ∑ b, γ b * e ((u • x a) b * eval (u • x a) P') := by
    rw [ev, k, hEvalFactor, ← k, ← ev, hRExpansion, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, show e ((u • x a) b) = t * scaledTranslatedThetaChar 4 W v b from congrFun k b]
    ring
  rw [map_sub, map_mul, map_sum, ← (hp (eval _ P)).1, g, map_sum, Finset.sum_mul, sub_eq_zero]
  exact Finset.sum_congr rfl fun b _ => by rw [(hp _).2, map_mul, eval_C, eval_X, mul_assoc]

end CanonicalHeights2.P
