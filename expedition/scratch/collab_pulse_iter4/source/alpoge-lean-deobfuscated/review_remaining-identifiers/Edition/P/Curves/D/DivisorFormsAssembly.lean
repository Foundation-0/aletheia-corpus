/- Reading edition
Combines a tower count bound with imported mixed Shimura height results to prove explicit
divisor form bounds with Ackermann-type constants for genus zero and positive genus
curves.
-/

import P.Curves.S.SectionHeightBoundCorollaries
import P.Curves.U.UniformCurveBoundsFromHeightInputs
import P.Curves.S.SplittingAndGenusHeightReductions

namespace ArithmeticCore.SmoothCurveData

theorem importedDivisorForms : DivisorForms2 := divisor_forms_of_inputs positive_genus_divisor_reduction genus_zero_line_reductions importedMixedShimuraHeightsProof

end ArithmeticCore.SmoothCurveData
