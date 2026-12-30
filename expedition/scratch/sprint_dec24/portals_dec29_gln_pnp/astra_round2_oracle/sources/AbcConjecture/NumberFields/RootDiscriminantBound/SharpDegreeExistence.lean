import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.Main
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.ComonotoneBound
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.CoprimeIndex
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.DivisionMatrix
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.FibreReduction
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.FibreShape
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.MoveToZero
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.PrimeIdealDistribution
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.SharpLaws
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TorsionIncrement
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TowerIndex
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedDivision
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedEvaluation
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedHeightSum
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.TwistedSections
import AbcConjecture.NumberFields.AllDegrees.Additive.Fibre.ValuesInTower

namespace AbcNumberFields.DegreeFree.Layer.Bounded

theorem existsSharpDegree_holds : ExistsSharpDegree :=
  existsSharpDegree_of_existsSharpOver existsSharpOver (sharpLawsOf twistedHeightSum twistedSections
    (twistedDivisionOf moveToZero divisionMatrix) (twistedEvaluationOf moveToZero) fibreShape
    (torsionGainOf towerIndex coprimeIndex valuesInTower shareIdeals comonotoneBound fibreShape) fibreReduction)

end AbcNumberFields.DegreeFree.Layer.Bounded
