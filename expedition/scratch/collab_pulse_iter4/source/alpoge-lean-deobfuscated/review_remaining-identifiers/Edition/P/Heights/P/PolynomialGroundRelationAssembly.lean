/- Reading edition
Assembles polynomial input data and combines them with a relation argument and degree
balance to establish the imported statement over the ground field.
-/

import P.Heights.C.CanonicalHeightBoundAssembly
import P.Heights.G.GroundRelationConditionAssembly
import P.AbelianHeights.G.GeneralMultiplierHeightBound
import P.Periods.G.GeneralPipelineAssembly
import P.Arithmetic.E.ExplicitAbelianHeightBounds
set_option autoImplicit false

namespace CanonicalHeights2.KernelAndGraphConditions
open ArithmeticCore.Effective.LocalIntegralityHeightBound PeriodLatticeRealization.UniformExplicitBoundsForm

theorem polynomial_input : ImportedInputs where
  dualInput := Poly.polynomial_input.dualInput
  dualPointsConsequence := Poly.polynomial_input.dualPointsConsequence
  dualPointsInput := Poly.polynomial_input.dualPointsInput
  dual_foundation2 := Poly.polynomial_input.dual_foundation2
  dualFoundationTriple := Poly.polynomial_input.dualFoundationTriple
  dualPointsReductionBound := Poly.polynomial_input.dualPointsReductionBound
  dualStepConsequence := Poly.polynomial_input.dualStepConsequence
  hDual5 := Poly.polynomial_input.hDual5
  dualShear := Poly.polynomial_input.dualShear
  shearForward2 := Poly.polynomial_input.shearForward2
  dualAuxiliaryReduction := Poly.polynomial_input.dualAuxiliaryReduction
  dualHeightJump := Poly.polynomial_input.dualHeightJump
  dualHeightInput := Poly.polynomial_input.dualHeightInput
  hSemistable := counting_prerequisites.model_metric_properties
  hThird4 := Poly.polynomial_input.hThird4
  sharedConsequence := Poly.polynomial_input.sharedConsequence
  hJoint7 := Poly.polynomial_input.hJoint7
  relationConsequence := Poly.polynomial_input.relationConsequence
  base_input3 := Poly.polynomial_input.base_input3
  commonSharedConsequence := Poly.polynomial_input.commonSharedConsequence
  heightCondition := Poly.polynomial_input.heightCondition
  rescaledSupportFiber := Poly.polynomial_input.rescaledSupportFiber
  hPeriodBalance := rounding_balance_identity.addition_certificate_holds
  clear_denominators := rounding_balance_identity.clear
  hPeriodBound3 := rounding_balance_identity.independent_chars_exist
  hPeriodApprox := rounding_balance_identity.separable_relation_exists
  hPeriodClear := rounding_balance_identity.integral_array_of_height_bounds rounding_balance_identity.clear
  hPeriodRealization := PeriodLatticeRealization.theta_height_at_division_points

theorem _root_.CanonicalHeights2.Poly.importedOverGroundProof : Poly.ImportedOverGround :=
  relation_condition polynomial_input (fun _ _ _ _ _ _ _ _ _ _ _ _ c g _ _ r s => c.heightBelow_of_idealBound counting_prerequisites g r s) Poly.importedHeightGapProof

end CanonicalHeights2.KernelAndGraphConditions
