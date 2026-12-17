/- Reading edition
Shows that level-four theta coordinates span the prescribed holomorphic sections and
constructs a faithful theta embedding compatible with the period quotient.
-/

import P.Heights.T.ThetaEmbeddingsAndSmallPointBounds
import P.Heights.H.HermitianFormsForSiegelPeriods
import P.Heights.L.LatticeRationalityAlgebra
import P.AdditionalResults.T.ThetaMultipliersAndHermitianCorrections
import P.AdditionalResults.L.LevelFourThetaParametrization
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights2.P
open ThetaArithmetic.T Transcendence.K Transcendence.K.PiIExponential Torsion5 Jacobian2 Matrix

theorem LatticeRationalityAlgebra.hPowLe10 {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.hCompact2, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.hFderivInj z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem LatticeRationalityAlgebra.span_bounded_elements_eq_top {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : CellAssignment W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (hcLe2 v.1 ⬝ᵥ remaining_condition W v)) * r (remaining_condition W v))
    (hShift23 : ∀ l v, R (v + localShiftPoint l) = ex ((4 : ℕ) ^ 2 * sym v (localShiftPoint l)) * R v) : ∃ γ : LayeredIndex (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ scaledTranslatedThetaChar 4 W v := by
  obtain ⟨π, hπ⟩ := s.exists_differential_equiv_rat
  have hFourNeZero : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.span_bounded_elements_eq_top (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : remaining_condition W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • remaining_condition W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : hcLe2 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • hcLe2 a.1 := funext fun i => by simp [hcLe2]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ hFourNeZero, hShift23, ← mul_assoc, ← ex_add, sym_smul_left, sym_smul_left, sym_antisymm a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, ex_zero, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ hFourNeZero, Finset.sum_apply] at this
  exact this

theorem complete_theta_embedding_exists : CanonicalHeights2.CompleteThetaEmbeddingExists := by
  intro h e W c₀ ε θ hPeriodModel T _ x τ ρ hPeriodPoints
  have s := hPeriodModel.sg
  obtain ⟨H, hH, k⟩ := SiegelPeriodHermitianForms.exists_hermitian_im_eq_symplectic s.1 s.2
  replace k (a b) : (hermitianForm H (remaining_condition W a) (remaining_condition W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, hHolo⟩ := ThetaMultiplierCorrection.holomorphic s hH k
  obtain ⟨Λ, hΛ, t⟩ := exists_level_four_parametrization s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  have hSurjCond : ∀ z, ∃ a, remaining_condition W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (remaining_condition W a)) • thetaLevel 4 W (remaining_condition W a) =
      Complex.exp (Real.pi / 2 * hermitianForm H (remaining_condition W a) (remaining_condition W a)) • scaledTranslatedThetaChar 4 W a := by
    rw [hHolo, SiegelPeriodHermitianForms.exp_pi_div_two_add_imaginary, s.shifted_eq_exp_smul, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (remaining_condition W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (standardLattice2 h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (remaining_condition W a) : V (Fin h)) : V (Fin h) ⧸ standardLattice2 h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : remaining_condition W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • thetaLevel 4 W z, ⟨⟨LatticeRationalityAlgebra.discrete_and_span_eq_top_of_int_coordinates P Λ fun a => ?_,
    ⟨Fintype.card (LayeredIndex (Fin h) 4), Λ, _, le_rfl, LatticeRationalityAlgebra.hPowLe10 t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F hFMem hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans LevelFourTheta.mem_lattice_iff_exists_shift
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := hSurjCond z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact hPeriodPoints.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := hSurjCond z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := ThetaMultiplierCorrection.mem_lattice_iff_exists_shift m
    obtain ⟨q, rfl⟩ := LatticeRationalityAlgebra.embed2 n0 hl
    exact ⟨τ q, (hu _ _).2 (hPeriodPoints.tor q)⟩
  · obtain ⟨b, rfl⟩ := hSurjCond l
    obtain ⟨l', rfl⟩ := ThetaMultiplierCorrection.mem_lattice_iff_exists_shift ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := hSurjCond z
    beta_reduce
    rw [v a, ← periodMap_add, v, s.thetaTorsion_add_lattice (by decide), periodMap_add, ThetaMultiplierCorrection.hermitian_pair_add_add, ThetaMultiplierCorrection.hermitian_pair_swap hH (remaining_condition W a) (remaining_condition W (localShiftPoint l')),
      smul_smul, smul_smul, ex, SiegelPeriodHermitianForms.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := hSurjCond z
    obtain ⟨c, hc⟩ := hPeriodPoints.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := hSurjCond z
    exact (hPeriodPoints.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := LatticeRationalityAlgebra.span_bounded_elements_eq_top s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul hFMem)
      (R := fun a => (Complex.exp (Real.pi / 2 * hermitianForm H (remaining_condition W a) (remaining_condition W a)))⁻¹ * F (remaining_condition W a))
      (fun a => by
        beta_reduce
        rw [hHolo, SiegelPeriodHermitianForms.exp_pi_div_two_add_imaginary]
        exact (LatticeRationalityAlgebra.mul_mul_inv_mul_cancel _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [periodMap_add, hF _ ((hΛ _).2 (LevelFourTheta.mem_lattice_iff_exists_shift.2 ⟨l, rfl⟩)), ThetaMultiplierCorrection.hermitian_pair_add_add, ThetaMultiplierCorrection.hermitian_pair_swap hH (remaining_condition W a) (remaining_condition W (localShiftPoint l))]
        exact LatticeRationalityAlgebra.curve_valuation_ratio_cases _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (SiegelPeriodHermitianForms.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := hSurjCond z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end CanonicalHeights2.P
