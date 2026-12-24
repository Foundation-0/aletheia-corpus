/- Reading edition
Defines the coercion of a family of field elements into a family of algebraic numbers,
viewing each value through the algebraic closure embedding.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.C.ComplexUniformizationAndTorsionStatements
import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace Hypotheses

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AbelianVarietyArithmetic
variable {K F : ComplexSubfield}

def toAlgNumbers {I : Type} (y : I → K) : I → AlgNumbers := fun i => y i

end Hypotheses
