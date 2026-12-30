import AbcConjecture.NumberFields.AllDegrees.Laws.SumMeetStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.LengthStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.CurveStatement

namespace AbcNumberFields.DegreeFree.Laws
open AbcNumberFields.DegreeFree.Layer

theorem numberFieldModelLaws_of_parts (sums : BoxLaw) (supInf : SupInfLaw) (step : StepBound) (extension : ExtensionLaw)
    (invariant : TwistInvariant) (lipschitz : TwistLipschitz) (indicator : TwistIndicator) (twistBox : TwistBoxLaw)
    (super : TwistSupermodular) (window : TwistWindow) (ray : TwistRay) (cross : TwistCrossDefect)
    (lenBound : LengthBound) (triangle : LengthTriangle) (index : LengthIndex)
    (exist : CurveExists) (height : CurveHeight) (reduction : CurveReduction) (gain : CurveGain)
    (curveStep : CurveStep) (level : CurveLevel) : NumberFieldModelLaws := fun A =>
  { nonneg := by norm_num
    box := ⟨sums A, supInf A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, twistBox A, super A, window A, ray A, cross A⟩
    len := ⟨lenBound A, triangle A, index A⟩
    curve := ⟨exist A, @height A, @reduction A, @gain A, @curveStep A, @level A⟩ }

end AbcNumberFields.DegreeFree.Laws
