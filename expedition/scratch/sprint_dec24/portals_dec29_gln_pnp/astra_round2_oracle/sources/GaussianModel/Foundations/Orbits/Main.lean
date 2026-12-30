import GaussianModel.Foundations.Orbits.Theorems
import GaussianModel.Foundations.CodesAndCurves.CodesGiveCurves
import GaussianModel.Foundations.CodesAndCurves.Translation

namespace GaussianFoundations

class CurvesHaveGraphs : Prop where
  out {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) :
    ∃ (_ : MovingDivisors c) (_ : Graphs c) (_ : GraphBoxes c), RegularDivisors L ∧ Fibres c ∧ GraphHeights c

instance codesGiveWeil [CodesGiveCurves] [CurvesHaveGraphs] : CodesGiveWeil where
  out code lie i lip f := by
    obtain ⟨L, _, _, _, code', c, e, h⟩ := CodesGiveCurves.out code f.injective
    obtain ⟨_, _, _, _, _, _⟩ := CurvesHaveGraphs.out c
    exact c.weilInequality (h lip).2 (e ▸ (h lip).1.family) lie i

end GaussianFoundations
