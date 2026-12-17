/- Reading edition
Constructs a form and theta map from a lattice map into a period lattice, with imaginary
pairing scaled by sixteen and theta values proportional to level four values.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
import P.Heights.H.HermitianFormsForSiegelPeriods
import P.AdditionalResults.T.ThetaMultipliersAndHermitianCorrections
import P.AdditionalResults.L.LevelFourThetaParametrization
set_option autoImplicit false

open ThetaArithmetic.T Transcendence.K Matrix
theorem CanonicalHeights2.P.theta_data_of_period_lattice_map : CanonicalHeights2.LevelFourThetaPullback := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := CanonicalHeights2.P.SiegelPeriodHermitianForms.exists_hermitian_im_eq_symplectic s.1 s.2
  replace k (a b) : (hermitianForm H (remaining_condition W a) (remaining_condition W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := ThetaMultiplierCorrection.holomorphic s hH k
  obtain ⟨Λ', -, t⟩ := exists_level_four_parametrization s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  have p (z w) : hermitianForm (Nᴴ * H * N) z w = hermitianForm H (N *ᵥ z) (N *ᵥ w) := CanonicalHeights2.P.SiegelPeriodHermitianForms.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (remaining_condition W a)) • thetaLevel 4 W (remaining_condition W a) = Complex.exp (Real.pi / 2 * hermitianForm H (remaining_condition W a) (remaining_condition W a)) • scaledTranslatedThetaChar 4 W a := by
    rw [e, CanonicalHeights2.P.SiegelPeriodHermitianForms.exp_pi_div_two_add_imaginary, s.shifted_eq_exp_smul, smul_smul, ex]
  have hMulVecDiff : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • thetaLevel 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp hMulVecDiff).const_mul _).cexp).smul (t.diff.comp hMulVecDiff), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * hermitianForm H (remaining_condition W b) (remaining_condition W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := ThetaMultiplierCorrection.mem_lattice_iff_exists_shift m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← periodMap_add, v, s.thetaTorsion_add_lattice (by decide), periodMap_add, ThetaMultiplierCorrection.hermitian_pair_add_add, ThetaMultiplierCorrection.hermitian_pair_swap hH (remaining_condition W a) (remaining_condition W (localShiftPoint l')), smul_smul, smul_smul, ex,
    CanonicalHeights2.P.SiegelPeriodHermitianForms.e2 _ _ _ (k _ _)]
