/- Reading edition
Defines a final computable bound by twenty-two jump iterates and combines frame, Thue and
positive genus ingredients to prove explicit integral point counts on curves and ternary
form bounds.
-/

import P.Consequences.I.IntegralEquationsForLowDimensionalSets
import P.Consequences.E.EffectiveShearAndResultantBounds
import P.Consequences.S.SmallHeightAlgebraicSolutions
import P.Consequences.S.SmoothPointLaurentBranch
import P.Consequences.P.PoleSpaceDimensionLowerBound
import P.Consequences.L.LowGenusPoleSpaceClassification
import P.Consequences.P.PoleBoundedFunctionsAsFractions
import P.Consequences.D.DegreeOneFunctionCaseAnalysis
import P.Consequences.C.CubicRelationsFromBoundedFractions
import P.Consequences.B.BoundedDescentForTwoPoleData
import P.Consequences.B.BoundedDescentForSplitCubicData
import P.Consequences.R.RationalProjectionForCommonZeros
import P.Consequences.L.LineCellEstimateAssembly
import P.Consequences.A.AnnularCellDecomposition
import P.Consequences.L.LineCountFromCellDecomposition
import P.Consequences.I.IntegralPointBoundsViaCrossRatios
import P.Consequences.E.EllipticCaseCountReduction
import P.Consequences.I.IntegerPointsDichotomyAssembly
import P.Consequences.A.AffinePointDichotomyByElimination
import P.Consequences.P.PolynomialParametrizationPointBounds
import P.Arithmetic.C.CurveCountingAssemblyWrappers
import P.Arithmetic.S.ShiftEvaluationFormula
import P.Arithmetic.S.ShiftPreservesTotalDegreeBound
import P.Arithmetic.S.ShiftPreservesAbsoluteIrreducibility
import P.Arithmetic.S.ShiftPreservesCurveGenus
import P.Arithmetic.B.BivariateEvaluationCompatibility
import P.Arithmetic.M.MultivariateImageTotalDegree
import P.Arithmetic.B.BivariateHypersurfaceDimension
import P.Arithmetic.P.PositiveGenusPolynomialRigidity
import P.Arithmetic.S.ShiftedBoxCountReduction
import P.Arithmetic.M.ModularIndependenceAndCountingReductions
import P.Arithmetic.A.AckermannBoundsDirectProofs
import P.Consequences.C.ComputableCurveAndArithmeticCorollaries
import P.Consequences.P.PlacewiseMaximizersForLogHeight
import P.Arithmetic.N.NewPrimeLogBoundFromLocalOrders
import P.Arithmetic.L.LocalReciprocalVandermondeBound
import P.Arithmetic.R.ReciprocalVandermondeHeightBound
import P.Consequences.B.BoundedIntegralParametersForPlaneCurves
import P.Consequences.G.GenusZeroFromASingleGenerator
import P.Consequences.G.GenusOneCubicModelsAtSmoothPoints
import P.Consequences.S.SmallNumberFieldCubicPresentations
import P.Consequences.C.CommonRationalZerosOnMonicCurves
import P.Consequences.R.RationalPointCountsFromCubicPresentations
import P.Consequences.M.MonicPointBoundsAcrossPositiveGenera
import P.Consequences.M.MonicReductionByRationalShears

namespace ArithmeticCore.FinalExplicitBounds
open ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.ReciprocalDifferenceHeights ArithmeticResults ArithmeticResults.Curves2 ArithmeticResults.RelativeHeightBounds ArithmeticResults.IntegralPointCounting

def finalBound : ℕ → ℕ := jump2^[22] fun b => ack (4 * b + 21) (b + 5)

theorem final_bound_eq_jump_seven_six : finalBound = jump2^[7] (jump2^[6] heightThreshold5) := by
  rw [finalBound, heightThreshold5, ← Function.iterate_add_apply, ← Function.iterate_add_apply]

theorem computable_final_bound2 : Computable finalBound := by
  rw [final_bound_eq_jump_seven_six]
  exact CountingAndHeightBounds.computable_iterate_jump2 computable_amplify_growth
    (CountingAndHeightBounds.computable_iterate_jump2 computable_amplify_growth (height_bound_function_computable computable_amplify_growth) 6) 7

theorem point_counting_reduction_steps : PointCountingReductionSteps :=
  ⟨integral_system_of_dim_le_one, elimination_bounds_of_lift, small_solution_of_lift, smooth_point_branch_exists, pole_space_dim_lower_bound, genus_le_one_dichotomy, fraction_representation_of_reduced, degree_one_function_case,
    cubic_presentation_of_fraction_bounds, bounded_descent_two_pole_data, bounded_descent_split_cubic_data, bounded_parametrization_of_small_zero, common_zero_bound, cellEstimate_of_fibre, gradedFamily, line_count_of_cells,
    integral_point_bound_of_line, count_elliptic_case, integer_points_dichotomy, affine_dichotomy_of_elim_and_plane, point_bound_of_thin_and_space⟩

theorem positive_genus_ingredients : QuotientClosure.PositiveGenusBoundSteps :=
  ⟨QuotientClosure.genus_zero_of_pole_dimension_formula, QuotientClosure.genusOneCubicPresentation_of_reductions, QuotientClosure.scaled, QuotientClosure.common_zero_bound, QuotientClosure.cubic_point_bound_of_line,
    QuotientClosure.monic_bound_of_genus_estimates, QuotientClosure.point_bound_of_monic_bound⟩

theorem le_iterate_jump_of_growth {G : ℕ → ℕ} (h : Good G) (i b : ℕ) : G b ≤ jump2^[i] G b := by simpa using h.jump_iterate_mono 0 i b

section
variable {G : ℕ → ℕ} (h : Good G) (frames : DegreeBoundStatement G G)
include h frames

theorem frame_bound_holds_above : HoldsAbove (jump2^[6] G) BoundedDegreeDenseHeightBound := fun _ hG =>
  (height_bound_implications_of_lift ⟨h, fun b => (h.jump_iterate_mono 1 5 b).trans (hG b)⟩).2 frames

theorem thue_bound_holds_above : HoldsAbove (jump2^[6] G) UniformAffineZeroCountBound := fun _ hG =>
  ((CountingAndHeightBounds.curve_quantitative_reduction _ _ ⟨h.jump_iterate_step_bounded 1, fun b => by rw [← Function.iterate_add_apply]; exact hG b⟩).2
    ((height_bound_implications_of_lift ⟨h, fun _ => le_rfl⟩).2 frames)).2

theorem integral_point_bound_holds_above : HoldsAbove (jump2^[6] (jump2^[6] G)) IntegralPointBound :=
  point_counting_reduction_steps.auxiliary_arithmetic_input exists_two_chart_integral_basis AckermannBounds5.integral_basis_corollaries.2 log_height_eq_sum_of_max_coordinates
    (new_prime_bound_of_local_and_weighted local_vandermonde_order_lower weighted_prime_log_sum_le) discriminant_and_northcott_bounds (h.jump_iterate_step_bounded 6) (frame_bound_holds_above h frames) (thue_bound_holds_above h frames)

theorem positive_genus_bound_holds_above : HoldsAbove (jump2^[3] (jump2^[2] (jump2^[6] G))) QuotientClosure.PositiveGenusPointBound := by
  have g := h.jump_iterate_step_bounded 6
  have fibre := frame_bound_holds_above h frames
  have hFrames := thue_bound_holds_above h frames
  generalize jump2^[6] G = H at g fibre hFrames
  have j₀ : IteratedLift 1 H (jump2^[1] H) := ⟨g, fun _ => le_rfl⟩
  have j₁ : IteratedLift 1 (jump2^[1] H) (jump2^[2] H) := CountingAndHeightBounds.iterated_lift_between_jumps g 1 1 0
  have facts := discriminant_and_northcott_bounds _ _ j₀.lift
  exact positive_genus_ingredients.positive_genus_bound_after_three_jumps AckermannBounds5.integral_basis_corollaries.2 smooth_point_branch_exists
    (pole_space_dim_lower_bound exists_two_chart_integral_basis AckermannBounds5.integral_basis_corollaries.2) genus_le_one_dichotomy (fraction_representation_of_reduced exists_two_chart_integral_basis)
    (new_prime_bound_of_local_and_weighted local_vandermonde_order_lower weighted_prime_log_sum_le) (g.jump_iterate_step_bounded 2) (small_solution_of_lift _ _ j₁ facts (elimination_bounds_of_lift _ _ j₀.lift))
    (line_count_of_cells gradedFamily _ _ j₁.lift facts (cellEstimate_of_fibre log_height_eq_sum_of_max_coordinates _ (fibre _ (le_iterate_jump_of_growth g 1))))
    fun _ hG => hFrames _ fun b => (le_iterate_jump_of_growth g 2 b).trans (hG b)

theorem integral_point_bound_of_growth : IntegralPointBound (jump2^[7] (jump2^[6] G)) := integral_point_bound_holds_above h frames _ ((h.jump_iterate_step_bounded 6).jump_iterate_mono 6 1)

theorem positive_genus_bound_of_growth : QuotientClosure.PositiveGenusPointBound (jump2^[7] (jump2^[6] G)) :=
  positive_genus_bound_holds_above h frames _ fun b => by
    rw [← Function.iterate_add_apply jump2 3 2]
    exact (h.jump_iterate_step_bounded 6).jump_iterate_mono 5 2 b

theorem exists_lift_integral_point_bound {W : ℕ → ℕ} (fibre : UnrestrictedDenseHeightBound W) (hW : ∀ b, W b ≤ G b) :
    ∃ G', Lift G' (jump2^[7] (jump2^[6] G)) ∧ UnrestrictedDenseHeightBound G' ∧ IntegralPointBound G' :=
  ⟨jump2^[6] (jump2^[6] G), IteratedLift.lift (i := 0) (CountingAndHeightBounds.iterated_lift_between_jumps (h.jump_iterate_step_bounded 6) 6 1 0),
    Integral.linear_discr_fibre_estimate_mono fibre fun b => (hW b).trans ((le_iterate_jump_of_growth h 6 b).trans (le_iterate_jump_of_growth (h.jump_iterate_step_bounded 6) 6 b)),
    integral_point_bound_holds_above h frames _ fun _ => le_rfl⟩
end

theorem lifted_vojta_le_base_bound (b : ℕ) : liftedVojtaBound b ≤ heightThreshold5 b := by
  have w := AckermannBounds5.lifted_vojta_lift_ack_fourteen
  have v : ∀ b, EffectiveDiophantineBounds2.importedVojtaConst b ≤ ack 12 (b + 5) := fun b => by rw [EffectiveDiophantineBounds2.importedVojtaConst]; exact imported_vojta_le_ack_twelve b
  have d : Good fun b => ack (4 * b + 21) (b + 5) := ⟨fun _ _ h => ack_le_ack (by omega) (by omega), fun b =>
    ((imported_vojta_const_is_growth.2 b).trans (v b)).trans (ack_le_ack (by omega) le_rfl)⟩
  refine ((le_iterate_jump_of_growth w.1 1 b).trans (w.2 b)).trans ?_
  rw [AckermannBounds5.ackFourteenBound, heightThreshold5]
  exact le_trans (ack_le_ack (by omega) le_rfl) (le_iterate_jump_of_growth d 9 b)

theorem auxiliary_arithmetic_input : IntegralPointBound finalBound := by
  rw [final_bound_eq_jump_seven_six]
  exact integral_point_bound_of_growth AckermannBounds5.base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold.1

theorem positive_genus_bound_after_three_jumps : QuotientClosure.PositiveGenusPointBound finalBound := by
  rw [final_bound_eq_jump_seven_six]
  exact positive_genus_bound_of_growth AckermannBounds5.base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold.1

open IntegralPointCounting2.SaturatedFiltration in
theorem curve_point_count_final_bound : ShiftedBoxCurveCountBound finalBound :=
  shifted_box_bound_of_inputs _ auxiliary_arithmetic_input shift_evalEval_formula shift_preserves_degree_bound shift_preserves_abs_irreducible shift_preserves_genus bivariate_eval_compat_holds
    total_degree_bound_holds hypersurface_dim_le_one polynomial_parameter_constant_holds shifted_box_reduction_holds

theorem exists_lift_height_and_integral_point_bound : ∃ G, Lift G finalBound ∧ UnrestrictedDenseHeightBound G ∧ IntegralPointBound G := by
  rw [final_bound_eq_jump_seven_six]
  exact exists_lift_integral_point_bound AckermannBounds5.base_bound_is_growth HeightBounds12.combined_bounds_at_height_threshold.1 lifted_vojta_height_bound lifted_vojta_le_base_bound

theorem ternary_form_count_final_bound : IntegralPointCounting2.SphereCaps.IntegerCapCountBound finalBound :=
  have ⟨G, lift, fibre, hIntegralPointBound⟩ := exists_lift_height_and_integral_point_bound
  IntegralPointCounting2.ModularIndependence.lift_bound_of_fibre_and_point_bounds G _ lift fibre hIntegralPointBound

end ArithmeticCore.FinalExplicitBounds
