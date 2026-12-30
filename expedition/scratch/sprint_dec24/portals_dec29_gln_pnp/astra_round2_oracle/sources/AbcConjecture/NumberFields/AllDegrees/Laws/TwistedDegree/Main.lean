import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.DegreeSupermodular
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.IndexSummable
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.BusemannSupermodular
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.LevelIntervalSplit
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLipschitz
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLevelInterval
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistSupermodular

namespace AbcNumberFields.DegreeFree.Laws.TwistA

theorem twistSupermodular : TwistSupermodular :=
  twistSupermodular_of degreeSupLe supDefSummable busemannSupLe

theorem twistWindow : TwistWindow := twistWindow_of windowSplit

end AbcNumberFields.DegreeFree.Laws.TwistA
