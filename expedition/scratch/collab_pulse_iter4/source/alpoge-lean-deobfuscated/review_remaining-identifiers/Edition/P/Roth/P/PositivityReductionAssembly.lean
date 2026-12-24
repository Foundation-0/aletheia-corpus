/- Reading edition
Combines a closed form for simple recurrences with auxiliary estimates to derive
positivity bounds from supplied functions and establish the corresponding computability
reduction.
-/

module
public import P.Roth.B.BoundedLaurentMonomialReduction
public import P.Roth.T.TorusMonomialsAndBoundedIndices
public import P.Roth.D.DominantPowerSumSignComparison
public import P.Roth.R.RecurrenceRootAndDeterminantHeights
public import P.Roth.T.ThresholdAndFiniteBoundComputability
public import P.Roth.T.TorusMinimizerCriticalEquation
public import P.Roth.S.SimpleRecurrencePositivityDecision
public import P.Roth.B.BivariateCharPolyHeightBound
public import P.Roth.R.RealityOfRestrictedComplexPowerSums
public import P.Roth.F.FormHeightByCoordinateHeights
public import P.Roth.S.ScalarHeightAsAbsoluteLogSum
public import P.Roth.S.ScalarHeightArithmeticAndEmbeddings
public import P.Roth.Q.QuantitativeTorusPowerApproximation
public import P.Roth.L.LeadingCoeffOfUnboundedRoots
public import P.Roth.S.SmallHeightImpliesTorsion
public import P.Roth.T.TorusExponentialPolynomialRoots
public import P.Roth.C.ConjugateNormGap
public import P.Roth.D.DominantModulusLayerNonvanishing
public import P.Roth.S.SmallMultiplicativeRelations
public import P.Roth.E.ExponentialPolynomialSubsequences
public import P.Roth.P.PolynomialRootLowerBoundFromHeight
public import P.Roth.N.NumberFieldTorsionOrderBound
public import P.Roth.T.TorusMultiplicativeParametrization
public import P.Roth.S.SimultaneousUnitCircleRecurrence
public import P.Roth.S.SimpleRecurrencePositivityCriteria
public import P.Roth.P.PositivityFromFiniteCriterion

public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2

theorem positivity_auxiliary_input : DominantSumNegativityWindowSpec :=
  negative_radius_sum_in_interval torus_monomial_index_reduction exists_bounded_torsion_exponent small_torsion_relations_generate
    small_height_root_of_unity twice_degree_height_eq_abs_log_sum scalar_height_basic_facts exists_torus_multiplicative_param
    quantitative_torus_approximation torus_laurent_negativity_gap_reduction exists_torus_minimizer_critical_eq exists_bounded_laurent_mul_matrix
    leading_coeff_vanishes_of_unbounded_roots charPoly_height_bound_holds root_norm_lower_bound_of_height

theorem positivity_bounds_of_inputs (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : RecurrenceThresholdReduction A C :=
  positivity_criteria_of_aux_bounds A C simple_recurrence_height_bounds exists_bounded_torsion_exponent exponential_polynomial_subsequence
    real_power_sum_radius_restriction conjugate_norm_gap scalar_height_basic_facts form_and_affine_height_bounds
    power_sum_sign_comparison simultaneous_unit_circle_recurrence dominant_sum_infinitely_neg_of_torus_returns positivity_auxiliary_input

theorem computable_positivity_of_inputs : ComputableNonnegativityBounds :=
  exists_positivity_bounds simple_recurrence_height_bounds exists_bounded_torsion_exponent exponential_polynomial_subsequence
    real_power_sum_radius_restriction conjugate_norm_gap scalar_height_basic_facts form_and_affine_height_bounds
    power_sum_sign_comparison simultaneous_unit_circle_recurrence dominant_sum_infinitely_neg_of_torus_returns positivity_auxiliary_input
    computable_threshold_and_finite

theorem positivity_decision_of_inputs : positivityDecisionFromConstant :=
  positivity_of_finite_criterion computable_positivity_of_inputs decidable_positivity_of_cutoff

end ArithmeticCore.Roth2.Subspace2
