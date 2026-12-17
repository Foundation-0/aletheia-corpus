/- Reading edition
Combines bounded expansions of Wronskian powers with a base criterion to obtain normalized
theta systems and assembles the remaining hypotheses for admissible theta choices.
-/

import P.SpecialPoints.B.BundledThetaReductionInputs
import P.SpecialPoints.W.WronskianPowerExpansionBounds
import P.SpecialPoints.P.PolynomialBoundsForThetaNormalization

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.everyAtom
variable (H : RestIndex) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include H g
theorem bounded_wronskian_power_expansion : BoundedWronskianPowerExpansion F :=
  WronskianPowerBounds.bounded_wronskian_power_expansion ⟨H.lv, H.overflow_le_bucket_capacity, H.map_arithmeticAction2, H.frameworkInput, H.hDistLe6, H.it, H.ho, H.monoElt, H.ja, H.pr, H.id, height_domination_extension H, CoordPolynomial.rigidity_from_chart_input (assemble7 H) H.h2⟩ (bounded_contracting_stabilizers H) g
theorem normalized_theta_from_faithful : NormalizedThetaFromFaithful F := ThetaNormalization2.normalized_theta_from_faithful H.hDistLe6 H.monoElt H.pr (singleton_base_criterion H) g (bounded_wronskian_power_expansion H g)
theorem all : BoundedPeriodDichotomy F → ColumnsFromBoundedPeriods F → IrreducibleFormBounds F → SubFamilyStable F → BoundedIrreducibleDecomposition F → AdaptedPolynomialBasis F → BoundedFormProperty (hxPolar^[9] F) := assemble_normalized_theta_bounds H (fun _ => normalized_theta_from_faithful H) g
theorem transportModel : BoundedPeriodDichotomy F → ColumnsFromBoundedPeriods F → IrreducibleFormBounds F → SubFamilyStable F → BoundedIrreducibleDecomposition F → AdaptedPolynomialBasis F → existsAdmissibleThetaChoice (hxPolar^[9] (hxPolar^[9] F)) := everyAtom_holds H (fun _ => normalized_theta_from_faithful H) g
end PureShimuraBounds2.ThetaCoordinateBounds.everyAtom
