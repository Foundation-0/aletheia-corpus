/- Reading edition
Assembles proofs of a valuation bound over transcendence bases and two specialization
statements from previously established matrix and filtration lemmas, and combines core
inputs into an explicit tower-type bound.
-/

import P.SpecialSubvarieties.Z.ZilberPinkDependencyAssembly
import P.Siegel.E.EffectiveDomainBoundsAssembly
import P.Siegel.E.EffectiveExponentAssembly
import P.Siegel.H.HeightAlternativeAssembly
import P.Siegel.E.ExplicitExponentsForModelExistence
set_option autoImplicit false
namespace GrowthBounds
open Siegel2 Siegel2.uniformHeightOrSubspace ZilberPinkAssembly3

theorem transcendence_valuation_bound_proof : FrobeniusProjectiveFiltration.ExplicitSmallValuationElement := FrobeniusProjectiveFiltration.assemble_chain_from_inputs FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16 FrobeniusProjectiveFiltration.integer_kernel_vector_bound FrobeniusProjectiveFiltration.inverse_variable_reflection FrobeniusProjectiveFiltration.BoxAuxIndex.ext FrobeniusProjectiveFiltration.everyAtom.denominator_clearing_bound3 FrobeniusProjectiveFiltration.everyAtom.h6
  FrobeniusProjectiveFiltration.BoxAuxIndex.exists_scalar_mul_integral_poly FrobeniusProjectiveFiltration.everyAtom.additional_joint_input_proof FrobeniusProjectiveFiltration.BoxAuxIndex.exists_derivation_of_transcendence_basis3 (ValuationGaloisDescent.uniform_exponent_of_derivative_bounds FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16 FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound)

theorem specialization_exists_proof : FrobeniusProjectiveFiltration.ExplicitModelExistence := FrobeniusProjectiveFiltration.Height3.explicit_model_existence FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound FrobeniusProjectiveFiltration.everyAtom.shear_to_monic_leading_term FrobeniusProjectiveFiltration.BoxAuxIndex.projective_height_properties FrobeniusProjectiveFiltration.everyAtom.denominator_clearing_bound3
theorem specialization_with_monomial_proof : FrobeniusProjectiveFiltration.ExplicitModelWithGenerator := FrobeniusProjectiveFiltration.explicit_model_with_generator FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound FrobeniusProjectiveFiltration.everyAtom.shear_to_monic_leading_term FrobeniusProjectiveFiltration.everyAtom.monic_relation_bound FrobeniusProjectiveFiltration.everyAtom.h6 specialization_exists_proof

theorem explicit_bound_of_core_inputs (defectIdeal : DerivedSubalgebraIndexBound) (hSizeBound9 : ReducedEntryBoundFromIntegralSize) : algebraicRelationHeightBound :=
  have o : Hypotheses := ⟨⟩
  have hCombinedSpec := effective_domain_chart_bounds_of_ingredients (coeff_norm_holds o) (prelim_auxiliary_hypothesis o) (atypical_estimates o) (local_uniformization2 o) (polynomial_perturbation_bounds2 o) (energy_valuation_bounds2 o) (minimal_lie_domain_properties2 o) (block_lie_products o) (lie_domain_transport_by_iso o) defectIdeal
    (lie_analytic_base o) (one_le_j o) (lambda_bounds_hold o) (uniformization_jacobian_cube o) (analytic_uniformization_assembled o) (analytic_uniformization_base3 o) (recursive_bound_spec_holds o)
    (analytic_uniformization_lie_consequence o) (analytic_uniformization_composite o) (clifford_sums_estimate o) (canonical_height_bound_for_induced_hom o) (uniformization_density_fact o)
  have rel := I.lattice_kernel_generators_bound (frobenius_degree_input o) (atom_star o)
  have hISpec := I.assemble_bounds (prelim_auxiliary_hypothesis o) (aux_index_holds o) (lambda_bounds_hold o) (analytic_uniformization_lie_base o) (lie_analytic_dvd_input o) (lie_analytic_divisibility o) (level_four_periodic_vectors_fixed2 o) (conjugation_estimates_hold o)
    (frobenius_degree_input o) (box_aux_index_ext o) (uniform_height_block_diagonal o) (uniform_height_doubling o) (uniform_height_model_pair o) rel
    (pairedRowProduct.integral_poly_degree_exponent_bound (mul_s2_condition o) (atom_filtration o) (additional_joint_input_proof2 o)) (paired_row_sections o)
  have lv := main_proof2 hCombinedSpec hISpec (R.projective_bound (prelim_auxiliary_hypothesis o) (frobenius_degree_input o) (atom_filtration o) (two_le_shift o) hSizeBound9) (uniform_height_reduction_relation o) (uniform_height_model_assembly o)
    (bounded_projector_realization4 o) (rescale_unit o) (joint_index_input o) (joint_rescale_input o) (uniform_height_charts_consequence o) (uniform_height_key_consistency o) (uniform_height_relation_input o)
    (uniform_height_ultralimit_filtration o) (rounded_average o) (joint_rounding_input o) (uniform_height_galois_charts o) (coordinate_denominator_bound2 o) (uniform_height_joint_index o) (lambda_bounds_hold o)
    (analytic_uniformization_lie_base o) (recursive_bound_spec_holds o)
  have cls := AnalyticRigidity.classification_of_local_bounds specialization_with_monomial_proof transcendence_valuation_bound_proof (atom_star o) (I.degree_bound_of_relation_transfer rel) lv (R.theta_scheme_exponent_bound (uniform_height_key_input o))
    (FrobeniusInputs.level_exponent_bound_of_aut (local_charts_cover_places2 o) (base_frame_input o) (theta_translation_level_monotone2 o)) (uniform_height_frobenius_assembly o) (frobenius_relation_consequence o) (frobenius_atom_consequence o) (uniform_height_inertia_component o)
    AnalyticRigidity.growth_main
  explicit_tower_of_inputs ValuationGaloisDescent.discr_log_bound_exponent (effective_conductor_inertia_bound o) (AnalyticRigidity.combine_classification_and_both_cases cls (uniform_height_chart_galois o) (uniform_height_chart_assembly o) (integral_conjugate o) (bounded_common_field_extension3 o)
    (bounded_field_extension_statement o) (ten_pow_eight_le_T_holds o) (polynomial_perturbation_bounds2 o) (uniform_height_key_input o)) (integral_scaling_height_bound4 o) (minimal_lie_domain_properties2 o)
end GrowthBounds
