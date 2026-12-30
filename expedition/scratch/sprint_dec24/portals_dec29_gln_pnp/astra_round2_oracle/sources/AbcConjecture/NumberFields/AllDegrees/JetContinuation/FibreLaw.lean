import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibrePairSum
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreGram
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.ConeFibre
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLabels
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.StrongPairBound
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.FibreLaw

namespace AbcNumberFields.DegreeFree

theorem fibreLawOf : FibreLawOf :=
  Continued.Curve.fibreLawOfParts_holds Continued.Curve.fibrePairSum Continued.Curve.fibreGram Continued.Curve.coneFibre
    Continued.Curve.curveLabels Continued.Curve.strongPairBound

end AbcNumberFields.DegreeFree
