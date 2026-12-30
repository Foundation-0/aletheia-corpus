import Mathlib
import AbelianVarieties.IsogenyEstimate.LegendreCurve.TorsionIntegralityReduction
import AbelianVarieties.IsogenyEstimate.LegendreCurve.AdditionFormulas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.C.TorsionIntegralityAndRelations

theorem torsionCoordinatesIntegral_of_abscissaValuationBound (h3 : TorsionAbscissaValuationBound) : TorsionCoordinatesIntegral := torsionCoordinatesIntegral_of_valuationBound h3

theorem c4y_of_c3val (h3 : TorsionAbscissaValuationBound) : C4y := c4y_of h3 legendreDuplicationFormula_holds

theorem c4diff_of_c3val (h3 : TorsionAbscissaValuationBound) : C4diff := c4diff_of h3 legendreDuplicationFormula_holds legendreSumDifferenceFormula_holds

end IsogenyEstimate.C.TorsionIntegralityAndRelations
