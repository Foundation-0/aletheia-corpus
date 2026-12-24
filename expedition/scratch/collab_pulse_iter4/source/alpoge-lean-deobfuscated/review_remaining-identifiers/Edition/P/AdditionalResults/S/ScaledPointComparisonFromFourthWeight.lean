/- Reading edition
Uses the evenness of four and a common scaling hypothesis to construct auxiliary data
giving a comparison of related points up to nonzero complex scaling.
-/

import P.Heights.C.CanonicalHeightReductionStatements
import P.Heights.A.AdditionLawDescentByDensity
import P.Heights.H.HomogeneousVanishingAndDerivatives
import P.Periods.N.NoetherNormalizationInLinearSpan
import P.Periods.N.NonzeroMinorOfInjectiveMatrix
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.L.LevelFourThetaParametrization
set_option autoImplicit false

open MvPolynomial Transcendence.K PeriodLatticeRealization PeriodLatticeRealization.PolyIntegerPoints CanonicalHeights2.P.HomogeneousVanishing in
theorem CanonicalHeights2.P.exists_scaled_point_comparison : CanonicalHeights2.ThetaCoordinatesCutOutInWeight := by
  intro g e W c ε θ periodModel T _ x τ ρ P y hTranscNe H
  have sg := periodModel.sg
  have ev : Even 4 := ⟨2, rfl⟩
  obtain ⟨Λ, -, hTSpec⟩ := ThetaArithmetic.T.exists_level_four_parametrization sg
  obtain ⟨π, hπ⟩ := sg.exists_differential_equiv_rat
  have hScaleEq : ∀ v, trivialAbelianVariety 4 W (((4 : ℕ) : ℝ) • v) = scaledTranslatedThetaChar 4 W v := fun v => _root_.funext (theta_const_eq_translate sg _)
  have hMulVecNe : ∀ v, scaledTranslatedThetaChar 4 W v ≠ 0 := fun v => hScaleEq v ▸ trivialAbelianVariety_ne_zero sg ev four_ne_zero _
  have hProportional : ∀ v, ∃ s : ℂ, s ≠ 0 ∧ scaledTranslatedThetaChar 4 W v = s • thetaLevel 4 W (π v) := fun v =>
    ⟨_, left_ne_zero_of_smul ((sg.shifted_eq_exp_smul 4 v).symm.trans_ne (hMulVecNe v)), (sg.shifted_eq_exp_smul 4 v).trans (by rw [hπ])⟩
  have r1 : ∀ z, ∃ (a : _) (s : ℂ), s ≠ 0 ∧ trivialAbelianVariety 4 W a = s • thetaLevel 4 W z := fun z => by
    obtain ⟨v, rfl⟩ := π.surjective z
    obtain ⟨s, a, b⟩ := hProportional v
    exact ⟨_, s, a, (hScaleEq v).trans b⟩
  have r2 : ∀ a, ∃ (z : _) (s : ℂ), s ≠ 0 ∧ trivialAbelianVariety 4 W a = s • thetaLevel 4 W z := fun a => by
    obtain ⟨s, p, q⟩ := hProportional (((4 : ℕ) : ℝ)⁻¹ • a)
    rw [← hScaleEq, smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero)] at q
    exact ⟨_, s, p, q⟩
  have cp : HasSimultaneousNonvanishing (trivialAbelianVariety 4 W) := theta_simultaneous_nonvanishing sg ev id
  obtain ⟨F, hFDiff, hFSpec⟩ := exists_injective_tangent_matrices hTSpec.diff hTSpec.ne hTSpec.hFderivInj r1 r2
  obtain ⟨f, free⟩ := exists_algebraically_independent_selection F cp hFDiff fun a => exists_submatrix_det_ne_zero_of_injective2 (hFSpec a)
  have dep : ∀ L : (LayeredIndex (Fin g) 4 → ℂ) →ₗ[ℂ] Option (Option (Fin g)) → ℂ, ∃ Q : MvPolynomial (Option (Option (Fin g))) ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (relationDegree2 g 4) ∧ ∀ a, eval (L (trivialAbelianVariety 4 W a)) Q = 0 := fun L => by
    obtain ⟨R, h1, h2⟩ := exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * 4 ^ 2) ^ g)
    rw [Fintype.card_option, Fintype.card_fin] at h1
    have s : ∀ k, IsWeightedAutomorphic 4 W 1 fun a => L (trivialAbelianVariety 4 W a) k := fun k => by
      obtain ⟨S, a, b⟩ := ratio_scalar_descends L k
      simp only [b]
      exact IsWeightedAutomorphic.eval (w := 1) (isSection_theta_const sg ev) a
    exact exists_relation_of_dependent_evals (fun a => L (trivialAbelianVariety 4 W a)) h1 h2 fun i =>
      not_card_fun_option_le_pow g (IsWeightedAutomorphic.card_le_of_linearIndependent2 sg ev four_ne_zero (by positivity) (fun u => IsWeightedAutomorphic.eval (w := 1) s (h1 u)) i)
  have n0 : e ∘ y ≠ 0 := fun z => hTranscNe (_root_.funext fun i => (map_eq_zero e).1 (congrFun z i))
  obtain ⟨z, a, ha⟩ := hTSpec.closure_subset2 n0 fun R d hR hdProp => by_contra fun n => by
    obtain ⟨Q, hQData, hQBound, hQSpec⟩ := exists_homogeneous_degree_witness (p := trivialAbelianVariety 4 W) 0 (embeddingPrime fun H => cp Bool H) free dep (y := e ∘ y) hR (fun a => by
      obtain ⟨z, s, -, q⟩ := r2 a
      have u : eval (thetaLevel 4 W z) R = 0 := hdProp z
      rw [q, eval_smul_of_homogeneous hR, u, mul_zero]) n
    obtain ⟨r, hr⟩ := exists_monomial_expansion4 _ Q hQData
    refine hQSpec ?_
    rw [hr, CanonicalHeights2.P.HomogeneousVanishing.toTensor2]
    refine evalRight e r (fun t => CanonicalHeights2.tensorPower _ (x t)) (CanonicalHeights2.tensorPower _ y) H fun t => ?_
    obtain ⟨v, hRhoEq⟩ := QuotientAddGroup.mk_surjective (ρ t)
    obtain ⟨s, hs⟩ := P.val t v hRhoEq.symm
    have u := hQBound (((4 : ℕ) : ℝ) • v)
    rw [hScaleEq, hs, eval_smul_of_homogeneous hQData] at u
    have w := (mul_eq_zero.1 u).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (hs.symm.trans_ne (hMulVecNe v))))
    rw [hr, CanonicalHeights2.P.HomogeneousVanishing.toTensor2] at w
    exact w
  obtain ⟨v, rfl⟩ := π.surjective z
  obtain ⟨s, s0, hs⟩ := hProportional v
  have a0 : a ≠ 0 := left_ne_zero_of_smul (ha.symm.trans_ne n0)
  have q : scaledTranslatedThetaChar 4 W v = (s / a) • (e ∘ y) := by rw [ha, smul_smul, div_mul_cancel₀ _ a0, hs]
  obtain ⟨t, ht⟩ := P.all v _ y q
  obtain ⟨b, hb⟩ := P.val t v ht
  exact ⟨t, CanonicalHeights2.P.DenseAdditionLawDescent.exists_nonzero_smul_of_map_proportional e (div_ne_zero s0 a0) (left_ne_zero_of_smul (hb.symm.trans_ne (hMulVecNe v))) (congrFun (q.symm.trans hb))⟩
