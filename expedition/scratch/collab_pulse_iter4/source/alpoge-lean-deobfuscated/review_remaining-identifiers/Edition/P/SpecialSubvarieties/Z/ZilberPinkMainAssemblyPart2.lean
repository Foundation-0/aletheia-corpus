/- Reading edition
Combines reduction, adapted basis and period domain inputs across ninety-nine iterated
scales to derive the general statement, a bounded equality expansion, and uniform
Ackermann-type bounds from analytic hypotheses.
-/

import P.SpecialSubvarieties.Z.ZilberPinkHypothesisBundleProjections
import P.SpecialPoints.J.JacobianAndLatticeBoundsAssembly
import P.SpecialPoints.M.MainUniformBoundAssembly

set_option autoImplicit false
namespace ZilberPinkAssembly4
open PureShimuraBounds2 PureShimuraBounds2.J TwoVarietyReduction
theorem with_iterated_reduction_inputs (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) {P : Prop} (k : ∀ F, (∀ i ≤ 99, ReductionInputs (hxPolar^[i] F) ∧ AdaptedPolynomialBasis (hxPolar^[i] F) ∧ PeriodCoordinatesSatisfyDomain (hxPolar^[i] F)) → P) : P :=
  have o : Hypotheses := ⟨h⟩
  (exists_choice_with_source (core_implication_chain o)).elim fun S n => use 14 fun F e g l => k (hxPolar^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨scaled_pair_bound_of_family_equation.at g l _ (by decide) (by omega), iterated_base_le_ack_eighteen e _ (by decide) (by omega)⟩, core_implication_chain o,
      (bounded_hermitian_domain_point_at_iterated_scale o).at g l _ (by decide) (by omega), (scheme_level_arithmetic_form_bounds o S n).at g l _ (by decide) (by omega),
      (poly_torsion_level_bound o S n).at g l _ (by decide) (by omega)⟩, (domain_projection_congruence_bounds_at_iterated_scale o).at g l _ (by decide) (by omega),
      (imported_model_with_auxiliary_bounds o).at g l _ (by decide) (by omega)⟩
theorem general_statement (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : UniformExplicitBoundsForm := with_iterated_reduction_inputs h fun _ k => Closure3.general_statement (to_combined_input h) _ (k 0 (by decide)).1
theorem exists_bezout_on_zero_locus (o : FinitenessBranchBridge.Hypotheses) : B.HasBoundedEqualityExpansion :=
  have v := U.everyAtom.norm_sq_variation_bounds o
  B.EqualityExpansion.exists_bezout_on_zero_locus v.n1 (FinitenessBranchBridge.approximate_quadratic_form_principle2 o) (FinitenessBranchBridge.height_bridge_theta_consequence o) v.tensor2 v.p2 v.lv v.overflow_le_bucket_capacity v.map_arithmeticAction2 v.al v.algRoot v.finiteIndex v.ho v.hOrderAux v.coordForm v.sp v.hDistLe6
theorem general_companion (h : AnalyticNumberTheoryHypotheses.ExplicitZetaAndFrobeniusBounds) : EffectiveImportedModelExistence :=
  have o := to_combined_input h
  with_iterated_reduction_inputs h fun F k => Q.related_result_of_reduction_inputs (FinitenessBranchBridge.canonical_heights_finiteness o) (FinitenessBranchBridge.polynomial_perturbation_bounds o) (FinitenessBranchBridge.bounded_symplectic_diagonalization3 o) (FinitenessBranchBridge.bounded_coordinate_descent2 o) (FinitenessBranchBridge.local_expansion_product o)
    (FinitenessBranchBridge.local_expansion_chart_bound o) (FinitenessBranchBridge.numerical_bounds2 o) (FinitenessBranchBridge.automorphic_closed_set_criterion2 o) (FinitenessBranchBridge.local_analytic_frame_coordinates o) (FinitenessBranchBridge.local_expansion_closure o) (exists_bezout_on_zero_locus o) (FinitenessBranchBridge.theta_height_parallelogram_bounds4 o)
    (PureShimuraBounds2.F.everyAtom.toFamily2 o) (PureShimuraBounds2.F.everyAtom.survives o) F (k 0 (by decide)).1.inducedMap.1 (one_le_second_constant F ▸ (k 3 (by decide)).2.1) (scaled_second_constant_le_aux F ▸ (k 4 (by decide)).1)
end ZilberPinkAssembly4
