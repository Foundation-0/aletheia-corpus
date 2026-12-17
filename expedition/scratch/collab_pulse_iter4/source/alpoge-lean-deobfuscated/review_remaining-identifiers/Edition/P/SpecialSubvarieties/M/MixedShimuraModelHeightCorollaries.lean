/- Reading edition
Derives the mixed Shimura model height statement from a three step bound and obtains the
required bound from the supplied hypothesis.
-/

import P.SpecialSubvarieties.A.AckermannComponentEstimateAssembly
import P.SpecialSubvarieties.F.FinalBoundsFromHypotheses
import P.SpecialSubvarieties.O.OptimalTransportAndFinalAssembly
import P.SpecialSubvarieties.C.ConeDefinabilityProof
import P.SpecialSubvarieties.O.OptimalFinitenessProof
import P.SpecialSubvarieties.O.OptimalDescentProof
import P.SpecialSubvarieties.T.ThetaFormRepresentation
import P.SpecialSubvarieties.S.SupClosureSizeProof
import P.SpecialSubvarieties.C.CongruenceSubgroupEmbedding

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 MixedShimura3 MixedShimura3.ZilberPinkAssembly ShimuraComponentBounds.Q
open PureShimuraBounds2.K.everyAtom ZilberPink3.J
theorem six_level_three_step_bound : AtIteratedScale 6 (1 + 2) CongruenceEmbeddingExists := intStep (X := boundedFactorizationOnMinimalSpaces) (fun F g em n D μ₀ h R N b s hParam l => by
  obtain ⟨γ, r, B, 𝔲, e, s1⟩ := em n D μ₀ h R b s
  obtain ⟨e', s2, k⟩ := SymplecticReduction.congruence_level_embedding_holds geometric_arithmetic_inputs lie_and_local_inputs algebraic_height_properties hDist9_2.good F g n D μ₀ h γ r B 𝔲 e _ N s1 hParam (l.trans (lt_growth_self g R).le)
  have u : F (F R) ≤ PureShimuraBounds2.hxPolar F R := iterate_mono_count (m := 2) (n := 99) g (by norm_num) R
  exact ⟨γ, r, B, 𝔲, e', LevelChoiceProof.isFormula_set_eq s2 u, fun M Λ a c => k M Λ a ((Nat.factorial_dvd_factorial u).trans c)⟩) bounded_factorization_frame
theorem statement_of_height_inputs {S : Scheme2} (x : CoreHypotheses2 S) : EffectiveMixedShimuraModelForm := by
  have hx := hJT (OptimalFinitenessProof.exp_mul_exp_heisenberg geometric_arithmetic_inputs complex_equivalence_extension defectIdeal algebraic_height_properties kerFixedField theta_base_compat) (up (projectiveNumerator x) 19 930) (frame_bounds_of_core_hypotheses x).1
  have hAux := intStep (X := (TenVarPoly · S)) (Y := (RationalImageAndCanonicalHeightBound · S)) (fun F g p => firstRadius.embed2 geometric_arithmetic_inputs lie_and_local_inputs (structural_identity ⟨⟩) galois_equivariant_theta_ratios (ZilberPinkAssembly2.finitely_generated_from_family ⟨⟩) siegel_tests_exist
    (IsProductDecomp.sum_inclusion_projection PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height) F S g p.nm) (projectiveNumerator x)
  have sz : AtIteratedScale 6 1 sizeBoundSupClosure := fun _ g _ => SupClosureSizeProof.size_bound_sup_closure_holds geometric_arithmetic_inputs (linear_input_of_heights ⟨⟩) (derived_linear_input ⟨⟩) algebraic_height_properties PureShimuraBounds2.B.HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height PureShimura2.LinearGroup.HeightBoundedSubspaces.integral_descent_of_height_bounds g
  have g := PureShimuraBounds2.J.ground_base_scale (m := 19) (by decide)
  obtain ⟨p, hPredsDefinable, hScalarsFormula, hEvalAdNeg, hFourCoord, hJacobianDef, hBoundedEquiv⟩ := hAnalytic2 (up (projectiveNumerator x) 19 940) (hAnalytic2 (up six_level_three_step_bound 19 940) (hAnalytic2 (up group_compatibility_of_lifts 19 940) (hAnalytic2 (up (frame_bounds_of_core_hypotheses x).2 19 940)
    (hAnalytic2 (up hx 19 940) (hAnalytic2 (up hAux 19 940) (up sz 19 940)))))) _ g le_rfl
  exact final_assembly6 GrowthBounds.smul_up_eq_self (product_coefficient_result ⟨⟩) (linear_input_of_heights ⟨⟩) (derived_linear_input ⟨⟩) ConeDefinabilityProof.matrixCentralizer (OptimalDescentProof.opt geometric_arithmetic_inputs (heights_statement ⟨⟩) lie_and_local_inputs.base
    (linear_input_of_heights ⟨⟩) (base_structure_input ⟨⟩) (derived_linear_input ⟨⟩) (coefficient_input ⟨⟩) (structural_identity ⟨⟩) (product_coefficient_result ⟨⟩) (projective_variety_input ⟨⟩) (structural_consequence ⟨⟩) (combined_lie_result ⟨⟩) (combined_structure_result ⟨⟩) (model_input ⟨⟩) (height_reduction_result ⟨⟩) (model_compatibility ⟨⟩)) theta_base_compat closedness_statement p.inducedMap.toMonotoneWithAckermannLowerBound
    (fun R r => (PureShimuraBounds2.J.fin (by decide) (by decide) R r).trans (ack_mono_left R (by decide))) p.nm hPredsDefinable hScalarsFormula hEvalAdNeg hFourCoord hJacobianDef hBoundedEquiv
theorem importedMixedShimuraHeightsProof (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : EffectiveMixedShimuraModelForm := (PureShimuraBounds2.exists_choice_with_source (TwoVarietyReduction.core_implication_chain ⟨h⟩)).elim fun S n => statement_of_height_inputs (three_step_bound_of_parameter_data ⟨h⟩ S n)
end ShimuraComponentBounds.J
