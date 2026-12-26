/- Reading edition
Assembles special set descriptions, analytic curve criteria, reduction estimates and
period coordinate models to derive the uniformity statement under the combined hypotheses.
-/

import P.SpecialSubvarieties.A.AnalyticInputObligationDischarge
import P.SpecialPoints.C.CoordinateBoundsFromProjectiveRelations
import P.PureShimura.A.AnalyticCurvesInZariskiClosures
import P.PureShimura.D.DiscriminantEstimateAssembly
import P.SpecialPoints.P.PolynomialFamiliesAndCommutatorBounds
import P.SpecialPoints.L.LevelReductionAndFieldDegreeTransfer
import P.SpecialPoints.P.PeriodModelsFromLocalExpansion

set_option autoImplicit false
namespace PureShimuraBounds2.F.everyAtom
open FinitenessBranchBridge
variable (o : Hypotheses)
include o
theorem special_sets_and_minimal_closure : SpecialClosureSpec := PureShimura2.PrimeFiltrationFamily.M.height_statement_of_inputs (canonical_heights_finiteness o) (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o)
theorem special_closure_of_analytic_curve : CurveInducesAtypicalStatement := PureShimura2.negStep.M.disc_statement_of_inputs (polynomial_perturbation_bounds o) (finiteness_lie_consequence o) (n_side_input o) (domain_automorphism_properties o) (theta_algebraicity_from_torsion o) (analytic_uniformization o) (primary_structure_derived o)
  (auxiliary_estimate_input o) (combined_primary_estimate o) (theta_height_parallelogram_bounds4 o) (special_sets_and_minimal_closure o) (frame_nSide_holds o)
theorem withTensor : FundamentalDomainCoverExists := LevelReduction.exists_level_reduction_cover (canonical_heights_finiteness o) (adapted_polynomial_basis2 o) (component_bounds_transfer o)
theorem toFamily2 : SpecialStructureSpec := PureShimura2.LinearGroup.CoordinateAgreement.final_assembly_of_inputs (height_bridge_frame_statement o) (frame_product_expansion_norm_bounds o) (canonical_heights_finiteness o) (finiteness_lie_consequence o) (lie_domain_transport_by_isomorphism o) (special_point_countability_and_density o)
  (primeFiltration_find o) (special_sets_and_minimal_closure o) (local_expansion_product o) (withTensor o) (theta_algebraicity_from_torsion o) (galois_transport_of_lie_domains o)
theorem smul_up_eq_self : GrowthBounds.negStep.K.IsTrivialOn := ⟨base_frame_input o, height_bridge_frame_statement o, primary_structure_derived o, auxiliary_estimate_input o, frame_product_expansion_norm_bounds o, combined_primary_estimate o, theta_height_parallelogram_bounds4 o, binary_polynomial_input o, dyadic_theta_dependence4 o, unramified_discriminant2 o, primary_structure_input o⟩
theorem survives : OptimalFinitenessFromThetaBounds := optimal_finiteness_of_theta_inputs (smul_up_eq_self o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (local_expansion_closure o) (component_bounds_transfer o) (local_expansion_product o) (automorphic_closed_set_criterion2 o)
  (local_analytic_frame_coordinates o) (PureShimura2.negStep.M.bound_of_inputs (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_lie_consequence o) (theta_algebraicity_from_torsion o) (special_sets_and_minimal_closure o) (special_closure_of_analytic_curve o))
theorem dist_sq_le_of_segment : CountingYieldsCurveStatement := natSmulCancels.assemble_reduction_region_bounds (count_base o) (domain_automorphism_properties o) (adapted_valuation_estimates4 o) (nSide_composite_holds o) (nSide_count_statement o) (n_side_auxiliary o)
  (finiteness_branch_statement o)
theorem hcLe2 (S : PureShimura2.Scheme2) : PureShimura2.torsionLevelFromThreeBounds S := aux_flag_consequence o S (uniform_kernel_level_bound o S) (companion_branch_scheme o S) (effective_companion_assembly o S)
theorem modular_uniform_below_budget (hFinMod : PeriodCoordinatesSatisfyDomain) : Uniform3 := Nonempty.elim (rank_structure o) fun S =>
  uniform_of_explicit_tower_bounds (survives o) (withTensor o) (quadratic_projection_bound o) (toFamily2 o) (LevelReduction.assemble_level_degree_bounds (theta_paired_row_product o) (special_sets_and_minimal_closure o)) (dist_sq_le_of_segment o) hFinMod (hcLe2 o S)
theorem hFinMod : PeriodCoordinatesSatisfyDomain := model_bound_of_growth_and_coordinates (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_expansion_chart_bound o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o)
omit o in
theorem uniform_of_zeta_and_frobenius_bounds (h : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) : Uniform3 := modular_uniform_below_budget ⟨h.zeroFreeRegion, h.ch⟩ (hFinMod ⟨h.zeroFreeRegion, h.ch⟩)
end PureShimuraBounds2.F.everyAtom
