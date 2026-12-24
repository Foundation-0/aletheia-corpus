/- Reading edition
Proves bounded symplectic basis change with linear constant in the dimension by invoking a
core statement.
-/

import P.PureShimura.B.BoundedSymplecticBasisOfProjector
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.S.SymplecticPeriodRealizationBounds
import P.PureShimura.P.PeriodMapEffectiveStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
namespace PureShimura2.SubdataAndModularForms
open Matrix
section ProjectionReduction
variable {m : ℕ}
end ProjectionReduction
theorem symplectic_basis_change_holds : boundedSymplecticBasisChange := fun m => ⟨2 * m + 3, PureShimuraBounds2.SymplecticPeriods.base_const_witness m⟩
end PureShimura2.SubdataAndModularForms
