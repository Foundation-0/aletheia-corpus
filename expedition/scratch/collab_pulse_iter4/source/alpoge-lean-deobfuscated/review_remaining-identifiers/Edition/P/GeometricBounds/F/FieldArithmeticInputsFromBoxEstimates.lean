/- Reading edition
Combines box estimates and compatibility of discs with pullbacks with Laurent filtration
results to assemble the field arithmetic inputs.
-/

import P.GeometricBounds.M.MarkedFiltrationArithmeticInterfaces
import P.GeometricBounds.A.AuxiliaryEstimatesAssemblyPart2
import P.GeometricBounds.A.AuxiliaryParameterEstimatesBundlePart2
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields

namespace ArithmeticCore.MilnorWood2.StepBounds
open Genus2 Genus2.HasUniversalTranslatedEvaluator Genus2.Scheme2

theorem field_arithmetic_inputs (boxEstimates : BoxEstimates) (structureData4 : DiscAndPullbackCompatibility) : StepBoundInputs :=
  have c := LaurentFiltrations.gradedFamily
  have s := c.order_zero_constant_coeff
  have hHeightAux := semigroup_relations_of_height_bounds height_scale_estimates2
  have pre := recursive_filtration_construction s height_scale_estimates2 hHeightAux (laurent_root_existence_and_bounds height_scale_estimates2)
  have hStepAux := universal_standard_filtration s pre
  have root := monomial_normalization_of_estimates s height_scale_estimates2
  ⟨boxEstimates, structureData4, ArithmeticModel.finite_place_facts, c, LaurentFiltrations.monomial_lift_from_series s, polynomial_lift_and_denominator_bounds, height_scale_estimates2, hStepAux, root,
    bounded_form_equations s polynomial_lift_and_denominator_bounds height_scale_estimates2 pre (cutoff_bound_of_order_bound weighted_eigenvalue_order_bound) finite_standardness_criterion,
    bounded_discriminant_polynomials s polynomial_lift_and_denominator_bounds height_scale_estimates2 hHeightAux hStepAux (integral_closure_witness_criterion c hHeightAux),
    assemble_translated_evaluator c polynomial_lift_and_denominator_bounds height_scale_estimates2 hStepAux root (basis_change_coefficient_bounds s height_scale_estimates2),
    residue_powers_of_small_coordinates c residue_approximation_at_simple_root (residue_reduction_valuation_ring c), form_relation_scaling_compatibility c, ramification_modulus,
    curve_pullback_weight_vanishing boxEstimates structureData4⟩

end ArithmeticCore.MilnorWood2.StepBounds
