/- Reading edition
Combines canonical height, frame, expansion and algebraicity inputs with the orbit cut-out
transfer to obtain component bound transfer and then the main theorem.
-/

import P.SpecialPoints.H.HypothesisDischargeWiring
import P.SpecialPoints.E.ExplicitBoundAssembly
import P.SpecialPoints.B.BlockDiagonalProjectionConstruction
import P.PureShimura.L.LevelStructureCardinalityBound
import P.PureShimura.H.HolomorphicDeterminantSections
import P.SpecialSubvarieties.A.AtypicalCountAssembly
import P.SpecialPoints.R.RationalMatrixHeightBounds
import P.SpecialPoints.C.CongruenceRigidityForTorsion
import P.SpecialPoints.A.ArithmeticLatticeIndexBound
import P.SpecialPoints.T.ThetaCharacterModularDescent
import P.SpecialPoints.F.FormCharacterizationProof
import P.SpecialPoints.S.StepFiberPointCounting
import P.SpecialPoints.B.BoundedEqualityExpansionProof
import P.SpecialPoints.D.DefinableSetsAndOrbitClosures
import P.SpecialPoints.C.CommensurableComponentTransfer
import P.PureShimura.C.ComplexStructureAlgebraicBound
import P.SpecialSubvarieties.C.ConditionalHermitianZilberPinkAssembly
import P.SpecialSubvarieties.O.OptimalHeightAndWeightAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.B
open GrowthBounds GrowthBounds.ExplicitBoundsAndTwoVarietyInputs ZilberPinkAssembly3 HermitianTransfer.AlgIndependence

theorem unmatched_card_bound_of_mixing : EffectiveTowerAndOptimalityBounds :=
  have b := U.BlockDiagonalCompat.matrixBlock (prelim_auxiliary_hypothesis ⟨⟩)
  have g := U.PrimeToPTorsionGeneration.gen_spec_of_exists smul_up_eq_self b
  have l := U.uniformGeneralTypeBound.of_dist_le2 smul_up_eq_self (core_frame_statement ⟨⟩) (theta_bound_above_imaginary_floor ⟨⟩) (theta_invariance_input ⟨⟩) (prelim_consequence ⟨⟩) U.AlgebraicRelationProperty.published_result
  have c := U.EquationHeightBound.equation_height_bound_of_inputs (primary_structure_derived ⟨⟩) (auxiliary_estimate_input ⟨⟩) (combined_primary_estimate ⟨⟩) (defining_matrix_height_bound5 ⟨⟩)
  U.unmatched_card_bound_of_mixing (U.KeyVanishingStatement.key_from_inputs_proof smul_up_eq_self (lie_domain_algebraicity2 ⟨⟩) b (U.DimensionUltraproduct.upper_bound_of_constraints (local_uniformization2 ⟨⟩) (subalgebra_gradient_models2 ⟨⟩) (energy_valuation_bounds2 ⟨⟩) (block_lie_products ⟨⟩) b)
      (U.SliceLieAlgebra.lowerBound_of_routing smul_up_eq_self (local_uniformization2 ⟨⟩) (lie_domain_algebraicity2 ⟨⟩) b) g c) l (U.ProductEquationBound.product_equation_proof smul_up_eq_self b g U.FiniteGrowthAlgebra.inducedMap U.AlgebraicRelationProperty.published_result)
    (U.DescentVanishing.of_dist_le2 smul_up_eq_self (core_frame_statement ⟨⟩) (theta_bound_above_imaginary_floor ⟨⟩) (theta_invariance_input ⟨⟩) (prelim_consequence ⟨⟩) U.FiniteGrowthAlgebra.inducedMap U.AlgebraicRelationProperty.published_result l) (U.IterationCountBound.derive_level_vanishing_bound GrowthBounds.J.mem_admissible_iff smul_up_eq_self)
    (U.base_case_and_squaring_holds smul_up_eq_self GrowthBounds.J.mem_admissible_iff growth_at_twentieth_iterate Siegel2.explicit_projection_entry_bound weight_bound_assembly tower_bound_of_regular_zero_estimates combined_hypotheses.left_independent_input_proof (Siegel2.ThetaAndLieBounds.tower_bound_from_frame GrowthBounds.J.dyadic_theta_frame lie_congruence_divisibility)
      (combined_hypotheses.eqn (uniform_height_key_assembly ⟨⟩) combined_hypotheses.cut) GrowthBounds.J.htBound6 (Siegel2.ThetaAndLieBounds.explicit_bound_from_frame GrowthBounds.J.dyadic_theta_frame)) c growth_at_twentieth_iterate weight_bound_assembly tower_bound_of_regular_zero_estimates
theorem component_transfer_holds (cut_out_orbit_transfer : CutOutOrbitTransfer) : ComponentBoundsTransfer := transfer_from_equality_expansion J.canonical_heights_finiteness J.local_analytic_frame_coordinates (EqualityExpansion.exists_bezout_on_zero_locus (theta_height_parallelogram_bounds4 ⟨⟩) (approximate_quadratic_form_principle2 ⟨⟩) (height_bridge_theta_consequence ⟨⟩) (combined_primary_estimate ⟨⟩)
  (binary_polynomial_input ⟨⟩) J.canonical_heights_finiteness J.polynomial_perturbation_bounds J.lie_domain_transport_by_isomorphism J.theta_algebraicity_from_torsion J.local_expansion_closure J.component_bounds_transfer J.local_expansion_product J.automorphic_closed_set_criterion2 J.local_analytic_frame_coordinates
  J.local_expansion_of_canonical_heights J.finitely_generated_base) cut_out_orbit_transfer

theorem main_theorem_of_inputs (alg : SliceDimensionReduction) (hLiftInput : AdaptedFromAlgebraicity) (cut_out_orbit_transfer : CutOutOrbitTransfer) : componentBoundsFromHeights :=
  have s := HeightLinearAlgebra.main_statement_of_component_inputs HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height
  have d := TorsionRigidity.den (coeff_norm_holds ⟨⟩) (local_uniformization2 ⟨⟩) (block_lie_products ⟨⟩) (Siegel2.ThetaAndLieBounds.lie_size_exponent_bound (polynomial_perturbation_bounds2 ⟨⟩) Siegel2.explicit_projection_entry_bound)
  have i := heights_statement_holds J.canonical_heights_finiteness J.bounded_coordinate_descent2 J.local_expansion_product
  PureShimuraBounds2.B.top domain_points_have_hermitian_lifts jet_block_map_eq_top s (wiring_construction jet_block_map_eq_top HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height s) (convex_on HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height) d (TorsionRigidity.sector_and_auxiliary_inputs (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (atypical_estimates ⟨⟩) (local_uniformization2 ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩)
      (block_lie_products ⟨⟩) (lie_domain_transport_by_iso ⟨⟩) domain_points_have_hermitian_lifts jet_block_map_eq_top HeightLinearAlgebra.exists_generalized_inverse_of_bounded_height d Siegel2.explicit_projection_entry_bound) (IndexBound.defectIdeal Siegel2.explicit_reduced_metric_bounds Siegel2.explicit_integer_entry_trace_bound)
    (PureShimura2.SubdataAndModularForms.R.transfer_statement J.side_family_kernel_input PureShimura2.SubdataAndModularForms.complex_structure_algebraic_bound) PureShimura2.SubdataAndModularForms.T.level_structure_assembly (period_data_of_canonical_heights J.canonical_heights_finiteness i)
    (forms_descend_holds J.canonical_heights_finiteness J.bounded_coordinate_descent2 domain_points_have_hermitian_lifts (HermitianTransfer.AnalyticFrames.left_supplement_of_base domain_points_have_hermitian_lifts jet_block_map_eq_top) i)
    (FiberCounting.step_fiber_bound_holds (coeff_norm_holds ⟨⟩) (prelim_auxiliary_hypothesis ⟨⟩) (atypical_estimates ⟨⟩) (polynomial_perturbation_bounds2 ⟨⟩) (lie_domain_transport_by_iso ⟨⟩) RegularZeroBounds.complex_degree_closure_rules C.small_point_count_proof)
    (hLiftInput (alg J.ratio_integrality_input)) unmatched_card_bound_of_mixing (OptimalityTransfer.derive_level_vanishing_bound smul_up_eq_self (lie_domain_algebraicity2 ⟨⟩)) (OptimalityTransfer.component_bounds_assembly smul_up_eq_self (coeff_norm_holds ⟨⟩) (local_uniformization2 ⟨⟩) (auxiliary_scheme_statement ⟨⟩) J.canonical_heights_finiteness domain_points_have_hermitian_lifts
      (HermitianTransfer.RationalSubspaceDomains.lie_slices_compatibility (coeff_norm_holds ⟨⟩) (atypical_estimates ⟨⟩) (local_uniformization2 ⟨⟩) (block_lie_products ⟨⟩) domain_points_have_hermitian_lifts)) (component_transfer_holds cut_out_orbit_transfer) growth_at_twentieth_iterate Siegel2.explicit_projection_entry_bound

end PureShimuraBounds2.B
