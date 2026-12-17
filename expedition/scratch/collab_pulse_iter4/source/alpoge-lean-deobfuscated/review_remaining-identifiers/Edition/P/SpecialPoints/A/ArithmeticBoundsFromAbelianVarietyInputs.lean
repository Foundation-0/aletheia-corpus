/- Reading edition
Deduces arithmetic intersection bounds in the pure Shimura setting from the geometric
hypotheses, reduction inputs, the bounded form property and ordered levels.
-/

import P.SpecialPoints.A.ArithmeticBoundsFromModelReduction
import P.SpecialPoints.B.BoundedEquationsForSeparatingBases
import P.SpecialPoints.P.PrincipalCongruenceModelReduction
import P.SpecialPoints.A.ArithmeticIntersectionBoundAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.ProjectiveModelReduction.everyAtom
open FinitenessBranchBridge
theorem importedPureAnyModelBoundsProof (o : Hypotheses) (F : ℕ → ℕ) (ok : ReductionInputs F) (al : ThetaCoordinateBounds.BoundedFormProperty F) (lv : OrderedLevels) : ArithmeticIntersectionBounds := intersection_bounds_of_reduction o (CongruenceCountingBounds.eq_zero_of_zsmul_eq_zero (chart_bound_scale o))
  (IntegralSpansAndAdjointDegrees.separating_basis_construction (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o))
  (IntegralSpansAndAdjointDegrees.bounded_family_equation_replacement (projective_theta_image_invariance2 o) (compatible_family_of_fiber_data o) (model_valuation_lower_bound o) ThetaEval.EquivariantFiberConstruction.sym ThetaEval.ProjectiveImageBounds.shiftDerivation ThetaEval.AnalyticBranchSelection.exists_common_evaluation_basis2)
  (satisfiesChartEquations.fin (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_analytic_frame_coordinates o) (FinitenessProof.exists_bezout_on_zero_locus o) (theta_height_parallelogram_bounds4 o)) F ok al lv
end PureShimuraBounds2.ProjectiveModelReduction.everyAtom
