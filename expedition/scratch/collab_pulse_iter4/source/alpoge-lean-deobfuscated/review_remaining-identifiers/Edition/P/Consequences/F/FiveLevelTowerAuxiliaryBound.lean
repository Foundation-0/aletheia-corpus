/- Reading edition
Combines an existing estimate with an arithmetic constants result to obtain an auxiliary
bound using a five-level tower with cubic input.
-/

import P.Vojta.E.ExplicitAtlasBoundConclusionsPart2
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Consequences.L.LocalPairBoundsFromTangentFrames
import P.Consequences.V.ValuationUnitsAndPolynomialBounds

namespace ArithmeticResults.SumProduct2.ExplicitConstantsForm2
open ArithmeticCore.V.Vojta StatementData

theorem auxiliary_bound_five_level_tower : UnitEquationBound fun g => expTower 5 (10 ^ 8 * (g + 1) ^ 3) :=
  unit_bound_from_frame_holds polynomial_bound_properties2 _
      (ArithmeticResults.TorusEigenfunctions.local_pair_bound_from_frames polynomial_bound_properties2 _
      ArithmeticCore.V.AtlasAssembly.explicit_tangent_and_radical_bounds.1)

end ArithmeticResults.SumProduct2.ExplicitConstantsForm2
