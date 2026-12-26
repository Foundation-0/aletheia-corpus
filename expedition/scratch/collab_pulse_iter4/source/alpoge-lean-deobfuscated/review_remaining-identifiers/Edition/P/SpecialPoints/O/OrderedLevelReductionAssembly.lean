/- Reading edition
Combines bounded equality expansions, orbit transfer, and successive growth estimates with
reduction inputs to establish the ordered levels statement.
-/

import P.SpecialPoints.J.JacobianAndLatticeBoundsAssembly
import P.SpecialPoints.M.MainUniformBoundAssembly
import P.SpecialPoints.B.BoundedEqualityExpansionProof
import P.SpecialPoints.F.FormsClosureAndOrbitTransfer
import P.SpecialPoints.P.ProjectiveModelDescentConstructibility
import P.SpecialPoints.D.DescentDataAndDomainTransfer
import P.SpecialPoints.G.GaloisDescentForCutOutSets
import P.SpecialPoints.C.CountingBoundsAndCongruenceOrbits

set_option autoImplicit false
namespace PureShimuraBounds2.FinitenessProof
open FinitenessBranchBridge PureShimuraBounds2.F.everyAtom PureShimuraBounds2.J Closure3
variable (o : Hypotheses)
include o
theorem exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion := B.EqualityExpansion.exists_bezout_on_zero_locus (theta_height_parallelogram_bounds4 o) (approximate_quadratic_form_principle2 o) (height_bridge_theta_consequence o) (combined_primary_estimate o) (binary_polynomial_input o) (canonical_heights_finiteness o) (polynomial_perturbation_bounds o)
  (lie_domain_transport_by_isomorphism o) (theta_algebraicity_from_torsion o) (local_expansion_closure o) (component_bounds_transfer o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) (local_analytic_frame_coordinates o) (localExpansion_main o) (finitely_generated_base o)
theorem hProd5 : B.CutOutOrbitTransfer := B.FormAlgebra.cut_out_orbit_transfer (canonical_heights_finiteness o) (bounded_coordinate_descent2 o)
theorem frameEquations (F : ℕ → ℕ) (g : StrongGrowth F) (re : AdaptedPolynomialBasis (hxPolar (hxPolar (hxPolar F)))) : Q.BoundedDefiningMatrices (hxPolar (hxPolar (hxPolar (hxPolar F)))) :=
  have g1 := ground_iterate99 g.toMonotoneWithAckermannLowerBound
  have g2 := ground_iterate99 g1
  Q.frameEquations (canonical_heights_finiteness o) (local_analytic_frame_coordinates o) (exists_bezout_on_zero_locus o) (local_expansion_closure o) (automorphic_closed_set_criterion2 o) _
    ⟨ground_iterate99 g2, fun R => (g.hAtZero3 R).trans ((ground_le_iterate99 g.toMonotoneWithAckermannLowerBound R).trans ((ground_le_iterate99 g1 R).trans (ground_le_iterate99 g2 R)))⟩ re
    (Q.ignoreExtra (polynomial_perturbation_bounds o) (bounded_symplectic_diagonalization3 o) _ g2 (LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq ⟨g1, fun _ => le_rfl⟩)
      (LatticeExpressionJoinBound.TransferLemmas.bounded_subdatum_basis (LatticeExpressionJoinBound.linear_systems_have_bounded_solutions g1.le) ⟨g1, fun _ => le_rfl⟩ (LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq ⟨g.toMonotoneWithAckermannLowerBound, fun _ => le_rfl⟩)))
theorem ordered_levels_of_reduction_inputs (grading_rep : FrobeniusGradingExists) (F : ℕ → ℕ) (g : StrongGrowth F) (re : AdaptedPolynomialBasis (hxPolar (hxPolar (hxPolar F)))) (complexRe : AdaptedPolynomialBasis (hxPolar (hxPolar (hxPolar (hxPolar F)))))
    (ok : ReductionInputs (hxPolar (hxPolar (hxPolar (hxPolar F))))) : OrderedLevels := CongruenceCountingBounds.top (toFamily2 o)
  (PureShimuraBounds2.F.entriesBounded_frame_mul (smul_up_eq_self o) (canonical_heights_finiteness o) (lie_domain_transport_by_isomorphism o) (local_expansion_closure o) (component_bounds_transfer o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) (local_analytic_frame_coordinates o)
    (PureShimura2.negStep.M.bound_of_inputs (polynomial_perturbation_bounds o) (energy_valuation_bounds o) (finiteness_lie_consequence o) (theta_algebraicity_from_torsion o) (special_sets_and_minimal_closure o) (special_closure_of_analytic_curve o)))
  (Coordinates3.inv2 (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_expansion_chart_bound o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o))
  (right2.joint_consequence_of_inputs (chart_bound_scale o) (Transport3.finiteness6 (defining_matrix_height_bound3 o) (finiteness_z_branch_statement o) (canonical_heights_finiteness o)) Transport3.homogeneous_map_inverse_transfer AnalyticLiftContinuation.hGlb AnalyticLiftContinuation.preserves_pairing_of_additivity ThetaConstants.polynomial_fiber_bounds ThetaConstants.growthBound_scale) ProjectiveModelDescent.sigma_equivariant
  (ProjectiveImageBounds.algebraic_of_fiber_relation (key_consistency o) (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (automorphic_closed_set_criterion2 o) DegreeCutoffArgument.hIL (OrbitVanishing.orbit_vanishing_of_inputs DegreeCutoffArgument.hIL)) grading_rep
  (ProjectiveModelDescent.projective_model_descent_holds K.everyAtom.complex_equivalence_extension K.everyAtom.defectIdeal K.everyAtom.kerFixedField K.everyAtom.algebraic_height_properties) (ProjectiveModelDescent.composeLeft (canonical_heights_finiteness o) (local_analytic_frame_coordinates o) (exists_bezout_on_zero_locus o) (hProd5 o) (theta_height_parallelogram_bounds4 o)) _ ok complexRe (frameEquations o F g re)
end PureShimuraBounds2.FinitenessProof
