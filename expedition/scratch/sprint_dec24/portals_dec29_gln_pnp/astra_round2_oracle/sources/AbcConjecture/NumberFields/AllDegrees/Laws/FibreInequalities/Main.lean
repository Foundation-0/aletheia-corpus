import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.HeightAsSum
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.MultiplicationByVariable
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStep
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionSum
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStep
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactFibre
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TaylorCoefficients
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevelStep
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CurveStep
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevel
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.EvaluationKernelImage
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.EvaluationVolume
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionLowerBound
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.LinearFormDivision
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStep
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointBound
import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.SharpFibreHeight
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Main

namespace AbcNumberFields.DegreeFree.Laws.CurveB

theorem torsionSumLaw : TorsionSum :=
  torsionSum (torsionStep (evalKernelImage CurveA.volumeBoundLaw) mulTBound) CurveA.sectionDegreeLaw heightAsSum

theorem curveGainLaw : CurveGain :=
  curveGain_of (pointEvalBound (stepLower (divisionBound CurveA.volumeBoundLaw) torsionLower)
    (evalVolume CurveA.volumeBoundLaw) heightAsSum) CurveA.sectionDegreeLaw

theorem curveStepLaw : CurveStep := curveStep_of torsionSumLaw (contactFibre contactStep)

theorem curveLevelLaw : CurveLevel := curveLevel_of torsionSumLaw (levelStep taylorStep)

end AbcNumberFields.DegreeFree.Laws.CurveB
