import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.ReductionStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

namespace AbcNumberFields.DegreeFree.Laws.Box

def SupInfParts : Prop := TwistA.DegreeSupLe ∧ TwistA.SupDefSummable ∧ RedSupInf

end AbcNumberFields.DegreeFree.Laws.Box
