/- Reading edition
Extracts a natural number, a field and two maps with their required properties from a
stronger number field integrality hypothesis.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.D.DecompositionAndLatticeStatements
import P.SpecialPoints.T.TorsionValueReductionStatements

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2
variable {F : Sc} {S : Scheme2}
theorem extract_field_and_map_witnesses (h : LatticeExpressionJoinBound.BoundedSimpleDecomposition F) : ThetaCoordinateBounds.BoundedIrreducibleDecomposition F := fun D R s => let ⟨m, _, E, π, ι, a, b, _⟩ := h D R s; ⟨m, E, π, ι, a, b⟩
end PureShimuraBounds2.J
