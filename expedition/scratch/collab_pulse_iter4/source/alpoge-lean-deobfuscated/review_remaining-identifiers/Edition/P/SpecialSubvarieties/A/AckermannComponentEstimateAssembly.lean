/- Reading edition
Combines auxiliary implications and estimates for a chosen parameter to derive the
conditional Ackermann level 26 component bound.
-/

import P.SpecialSubvarieties.C.CoreHypothesisBundle
import P.SpecialSubvarieties.Z.ZilberPinkHypothesisBundleProjections
import P.SpecialPoints.D.DomainBoundsAndExplicitConstantsAssembly
import P.SpecialSubvarieties.P.PolynomialSchemeBoundsFromOrthogonality
import P.SpecialPoints.B.BoundedHomogeneousImageEquations
import P.SpecialPoints.C.CompactRealizationOfClosurePoints
import P.SpecialPoints.H.HomogeneousIntegralityAndRationality

set_option autoImplicit false
namespace ShimuraComponentBounds.J
open PureShimura2 TwoVarietyReduction
theorem first_auxiliary_input (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.SchemeClassFromZeroBound :=
  PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds.weightLevelSet
theorem four_input_implication (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.CompactRealizationReduction :=
  PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds.controlledTensor
theorem four_input_consequence (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.CompactProjectiveRealization :=
  (four_input_implication o) (theta_base_existence o) (prime_zero_locus_nonvanishing_dense o) (sample_domain_and_coordinate_expansion o) (nondegenerate_linear_projection_integrality o)
theorem paired_input_implication (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveClosureReduction :=
  PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds.bounded_projective_closure_reduction
theorem second_paired_input (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousEquationDegreeCutoff :=
  PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra.hIL
theorem paired_input_consequence (o : Hypotheses) : PureShimuraBounds2.ThetaCoordinateBounds.BoundedProjectiveClosure :=
  (paired_input_implication o) (sample_domain_and_coordinate_expansion o) (second_paired_input o)
theorem three_step_bound_of_parameter_data (o : Hypotheses) (S : Scheme2) (n : PureShimuraBounds2.J.HasBoundedEqualityExpansion S) : CoreHypotheses2 S :=
  ⟨n.2, FinitenessBranchBridge.uniform_kernel_level_bound (zero_free_region_and_frobenius_prime_inputs o) S, hAnalytic2 (up PureShimuraBounds2.J.scaled_pair_bound_of_family_equation 16 900) (hAnalytic2 (up (PureShimuraBounds2.J.of_groundRelation n) 16 900) (hAnalytic2 (up (domain_projection_congruence_bounds_at_iterated_scale o) 16 900) (up (poly_torsion_level_bound o S n) 16 900))),
    up (definable_basic_sets_at_period_points_at_iterated_scale o) 16 900, up (effective_domain_and_chart_bounds_at_iterated_scale o) 16 900, up (scheme_level_bounded_theta_setup o S n) 16 900, up (bounded_subdatum_basis_at_iterated_scale o) 16 900,
    up (bounded_form_and_independent_expansion_at_iterated_scale o) 16 900, up (canonical_theta_value_bounds_at_iterated_scale o S n) 16 900, up (uniform_bounded_data o S n) 16 900, up (imported_model_with_auxiliary_bounds o) 16 900,
    up (uniform_scheme_period_bound o S n) 16 900, PureShimuraBounds2.HeightSizeComparisons.everyAtom.eventual_domain_and_chart_bounds (zero_free_region_and_frobenius_prime_inputs o), bounded_frame_cover_from_theta_support o, first_auxiliary_input o, four_input_consequence o, paired_input_consequence o,
    partner_subspace_bounded_span o, uniform_siegel_level_estimates o, theta_field_degree_and_height_bound o, algebraic_bound_from_field_and_height o, compatibility_conditions_of_hypotheses o⟩
theorem importedMixedShimuraEffectiveBound (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : AckermannComponentBoundsForm := (PureShimuraBounds2.exists_choice_with_source (core_implication_chain ⟨h⟩)).elim fun S n => mid (three_step_bound_of_parameter_data ⟨h⟩ S n)
end ShimuraComponentBounds.J
