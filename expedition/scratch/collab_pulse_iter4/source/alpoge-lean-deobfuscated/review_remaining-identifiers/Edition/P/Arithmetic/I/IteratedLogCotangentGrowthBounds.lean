/- Reading edition
Combines growth regularity, subgroup structure, reduction and torsion estimates to
establish logarithmic cotangent bounds at several iterates of the imported growth
function.
-/

import P.Arithmetic.J.JumpIterateStepBounds
import P.Arithmetic.F.FiniteCosetsForDivisionSubgroups
import P.Consequences.A.AlgebraicSizeOfIntegerLinearForms
import P.Consequences.D.DimensionDescentBySmallPolynomials
import P.Consequences.G.GroupLawDegreeAndReductionEstimates
import P.Consequences.T.TorsionCoordinatesExceptional
import P.Consequences.F.FactorialDenominatorsForGroupLaw
import P.Consequences.U.UnivariateIntegralScaling
import P.Consequences.R.RelationPolynomialBoundAssembly
import P.Consequences.P.PolynomialEvaluationAlgebraicSize
import P.Consequences.G.GrowthBoundForPointsWithBasisData
import P.Consequences.S.SubgroupBoundsWithIdentityChartData
import P.Consequences.S.ScaledRelationPolynomialEstimates
import P.Consequences.E.EffectivePowersPreservingSubspaces
import P.Consequences.I.IteratedEndomorphismsAndPointBounds
import P.Consequences.A.AlgebraicSizeOfIntegerMultiples
import P.Consequences.D.DiscriminantEstimateByGrowthLift
import P.Consequences.B.BoundedBezoutForRootsOfUnity
import P.Consequences.L.LogCotangentGrowthEstimateAssembly

namespace ArithmeticCore.Effective.LogCotangent2

open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveDiophantineBounds2 ArithmeticResults.LogCotangent2

theorem reduceSubspacePreservingImage (j : ℕ) (h : 0 < j) : Size2.IntegralNormalization2 (ArithmeticCore.V.Vojta.jump2^[j] importedVojtaConst) :=
  have hBoxEst := ArithmeticCore.Effective.GeneratedCotangent2.box_estimates_above_vojta_const importedVojtaConst fun _ => le_rfl
  Size2.effective_noether_normalization _ _ (base_step_bounded j h) hBoxEst.1 hBoxEst.2.2.2.1

theorem bounded_specialization_equations_three_jumps : BoundedSpecializationEquations (ArithmeticCore.V.Vojta.jump2^[3] importedVojtaConst) :=
  relation_polynomial_bounds2 _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) (reduceSubspacePreservingImage 2 (by norm_num)) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2))

theorem bounded_arithmetic_difference_poly_seven_jumps : BoundedArithmeticDifferencePolynomial (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst) :=
  scaled_relation_bound_of_estimates integral_and_reduction_subgroups local_addition_and_torsion prime_torsion_displacement _ _ (jump_iterate_step_bounded 6 7) (jump_iterate_property 6)
    (lift_bound_using_good_reduction rational_subfield_degree_bound finite_torsion2 closed_subgroup_structure integral_and_reduction_subgroups _ _ (jump_iterate_step_bounded 1 6)
      (bounded_annihilator_of_degree_bound rational_subfield_degree_bound _ _ (base_step_bounded 1)))
    (torsion_height_bound_holds _ _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_step_bounded 5 6) (jump_iterate_property 4) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_property 4))
      (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1)) (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 4) (jump_iterate_property 3) bounded_specialization_equations_three_jumps))
    (cone_generator_bound_holds _ _ (jump_iterate_step_bounded 1 6) (jump_iterate_property 1)) (exceptional_integral_scaling_holds _ _ (jump_iterate_step_bounded 1 6)) (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 6) (jump_iterate_property 3) bounded_specialization_equations_three_jumps)
    (lift_subgroup_bound_at_identity _ _ (jump_iterate_step_bounded 3 6) (jump_iterate_property 3) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 3))
      (lift_bound_for_two_point_data _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2))) bounded_specialization_equations_three_jumps)

theorem unconditional_bound_eighth_jump : FactorialPeriodModuloFrame (ArithmeticCore.V.Vojta.jump2^[7] importedVojtaConst) :=
  combine_iterated_endomorphism_bounds uses_steps_of_subgroup_condition transcendence_of_logDeriv_holds _ _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_step_bounded 5 7) (jump_iterate_property 4)
    (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 4 5) (jump_iterate_property 4)) (lift_bound_using_integer_linear_forms _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1) (reduceSubspacePreservingImage 1 (by norm_num)))
    (derive_specialisation_size_bound _ _ (jump_iterate_step_bounded 3 4) (jump_iterate_property 3) bounded_specialization_equations_three_jumps) (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 4) (jump_iterate_property 1))
    (effective_semilinear_invariance _ _ (jump_iterate_step_bounded 1 4))

theorem log_cotangent_bound_ten_jumps : BoundaryFreeCosetHeightBound (ArithmeticCore.V.Vojta.jump2^[10] importedVojtaConst) :=
  log_cotangent_of_growth_estimates _ _ _ (jump_iterate_step_bounded 8 9) (jump_iterate_step_bounded 9 10) (jump_iterate_property 8) (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 8 9) (jump_iterate_property 8))
    (derive_generic_point_size_bound closed_subgroup_structure _ _ (jump_iterate_step_bounded 1 8).1 (bounded_generic_lift_reduction _ _ (jump_iterate_step_bounded 1 8) (jump_iterate_property 1)))
    (lift_integer_combination_size_bound _ _ (jump_iterate_step_bounded 1 8) (jump_iterate_property 1))
    (lift_bound_for_point_with_basis closed_subgroup_structure _ _ (jump_iterate_step_bounded 3 8) (jump_iterate_property 3)
      (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _ (jump_iterate_step_bounded 1 3) (jump_iterate_property 1))
      (lift_growth_stabilizer_bound specialisation_diff_stabilizer uses_steps_of_subgroup_condition _ _ (jump_iterate_step_bounded 2 3) (jump_iterate_property 2) (bounded_specialisation_holds _ _ (jump_iterate_step_bounded 1 2))) bounded_specialization_equations_three_jumps)
    (lift_bound_using_cyclic_bezout _ _ (jump_iterate_step_bounded 7 8) bounded_arithmetic_difference_poly_seven_jumps unconditional_bound_eighth_jump)
    (bounded_data_of_derivation_field (derivation_field_of_no_exact_forms exact_log_form_combination_vanishes) _ _ (jump_iterate_step_bounded 1 8) (jump_iterate_property 1)) (bounded_integral_approximation_of_jump_iterate 8 (by norm_num))
    (specialised_coordinate_height_bound_of_quantitative_inputs _ _ (jump_iterate_step_bounded 1 8) (jump_iterate_property 1)) (lift_discriminant_bound _ _ (jump_iterate_step_bounded 1 8))

end ArithmeticCore.Effective.LogCotangent2
