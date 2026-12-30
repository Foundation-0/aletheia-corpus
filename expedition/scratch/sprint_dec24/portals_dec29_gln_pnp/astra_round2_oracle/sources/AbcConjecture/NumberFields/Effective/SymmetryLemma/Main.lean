import AbcConjecture.NumberFields.Effective.SymmetryLemma.Assembly
import AbcConjecture.NumberFields.Effective.SymmetryLemma.IndependentCopies
import AbcConjecture.NumberFields.Effective.SymmetryLemma.DisjointTranslate
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Doubling
import AbcConjecture.NumberFields.Effective.SymmetryLemma.SymmetryBound
import AbcConjecture.NumberFields.Effective.SymmetryLemma.IndependentUniformApproximations
import AbcConjecture.NumberFields.Effective.SymmetryLemma.Moves

namespace AbcNumberFields.E.Spread
open AbcNumberFields.E.Rep

theorem spreadLaws_of_setup_representativeLaws (hV : VarTop) (hW : SetupLemmas) (hR : RepresentativeLaws) : SpreadLaws :=
  spreadLaws_of_parts hV hW hR SymmetryLemma.Indep.exchIndep_of SymmetryLemma.Indep.distEqOfIndep_of SymmetryLemma.Far.farOn_of SymmetryLemma.Double.symDouble_of
    SymmetryLemma.Top.symMono_of SymmetryLemma.Top.slopeTop_of SymmetryLemma.UniformApproximation.hatOffIndep_of SymmetryLemma.UniformApproximation.shapedSym_of SymmetryLemma.Moves.shapedOfTrk_of
    SymmetryLemma.Moves.shapedBox_of SymmetryLemma.Moves.shapedSmul_of SymmetryLemma.Moves.shapedNear_of SymmetryLemma.UniformApproximation.shapedMono_of SymmetryLemma.Moves.shapedComp_of

end AbcNumberFields.E.Spread
