/- Reading edition
Combines degree comparisons to construct compatible families, then uses model reduction,
basis construction, and ordered levels to derive arithmetic intersection bounds.
-/

import P.SpecialPoints.P.ProjectiveModelConstructionInputs
import P.SpecialPoints.H.HomogeneousQuotientsForAugmentedForms
import P.SpecialPoints.A.AugmentedCoordinateConeEquations
import P.SpecialPoints.M.ModelPairAutomorphismTransfer
import P.SpecialPoints.C.CompatibleProjectiveModelPairs
import P.SpecialPoints.L.LinearThetaComparisonFromGrowth
import P.SpecialPoints.A.AnalyticInversesForFormBases
import P.SpecialPoints.S.ScaledThetaPairComplexity
import P.SpecialPoints.B.BoundedProjectiveInverseConstruction

set_option autoImplicit false
namespace PureShimuraBounds2.ProjectiveModelReduction.everyAtom
open FinitenessBranchBridge ThetaEval
variable (o : Hypotheses)
include o
theorem compatible_family_of_fiber_data : EquivariantFiberLiftExists := ProjectiveImageBounds.equivariant_fiber_lift_exists2 ProjectiveImageBounds.shiftDerivation ProjectiveImageBounds.compare_of_coordinate_dependence (projective_theta_image_invariance2 o) (degree_height_comparison o) (model_valuation_lower_bound o) AnalyticBranchSelection.degree_le_of_bounded_shear
theorem intersection_bounds_of_reduction (slotDegree : principalModelReductionFromInputs) (sh : separatingBasisConstruction) (scaleChain : boundedFamilyEquationReplacement) (bounds_pull : ProjectiveModelReduction.ThetaTorsionAndClosedSubgroupBounds) (F : ℕ → ℕ) (ok : ReductionInputs F) (al : ThetaCoordinateBounds.BoundedFormProperty F) (lv : OrderedLevels) : ArithmeticIntersectionBounds :=
  bounds_pull ThetaEval.ProjectiveModelDescent.cut2 (slotDegree (ThetaEval.everyAtom.separating_forms_exist o) (AugmentedCoordinateCones.hFlatRep (canonical_heights_finiteness o) (local_expansion_chart_bound o) (numerical_bounds2 o) ProjectiveImageBounds.shiftDerivation)
    (AugmentedFormQuotients.reg2 (projective_theta_image_invariance2 o) (degree_height_comparison o) (canonical_heights_finiteness o) EquivariantFiberConstruction.sym ProjectiveImageBounds.shiftDerivation) (ThetaEval.everyAtom.projective_model_of_coordinates o) sh scaleChain
    (ProjectiveModelReduction.BasisChartInverses.basis_chart_inverse_conditions (projective_theta_image_invariance2 o) (defining_matrix_height_bound3 o) (canonical_heights_finiteness o) (Closure3.Transport3.finiteness6 (defining_matrix_height_bound3 o) (finiteness_z_branch_statement o) (canonical_heights_finiteness o)))
    (LinearThetaComparison.linear_theta_coordinate_comparison (canonical_heights_finiteness o) (bounded_coordinate_descent2 o) (local_expansion_product o) (local_expansion_chart_bound o) (numerical_bounds2 o) (automorphic_closed_set_criterion2 o))
    (ScaledThetaPairBounds.scaled_pair_bound_of_family_equation (canonical_heights_finiteness o) ProjectiveImageBounds.shiftDerivation) ScaledThetaPairBounds.scaled_pair_bound_of_coordinate_change satisfiesChartEquations.bounded_projective_inverse_polynomials (ScaledThetaPairBounds.hControl5 K.everyAtom.kerFixedField K.everyAtom.algebraic_height_properties) F ok al) lv
end PureShimuraBounds2.ProjectiveModelReduction.everyAtom
