import Mathlib
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvarianceOfAdditivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F

theorem kernelPolyCoeffInTwoTorsionField_holds : IsogenyEstimate.F.KernelPolyCoeffInTwoTorsionField :=
  IsogenyEstimate.F.DivisionPolyDescent.kernelPolyCoeffInTwoTorsionField_of_ptAdd (fun K _ _ W _ fr => (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.1)

end IsogenyEstimate.F
