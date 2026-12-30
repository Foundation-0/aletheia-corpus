import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLabelLipschitz
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveFromWitness
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessSum
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessConstant
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OrderWitness
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderStandardFrame
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.OneOrderTransport
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveFromOrders
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.OrbitCongruence

namespace AbcNumberFields.DegreeFree

theorem curveLawOf : CurveLawOf :=
  Continued.Curve.curveLawOfOrders_holds Continued.Curve.curveLabelLip Continued.Curve.curveFromWitness
    Continued.Curve.witnessBoxAt Continued.Curve.witnessConst Continued.Curve.orderWitness Continued.Curve.oneOrderStd
    Continued.Curve.oneOrderTransport Continued.orbitCongrAll

end AbcNumberFields.DegreeFree
