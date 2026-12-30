import AbcConjecture.NumberFields.RelativeDiscriminant.Assembly
import AbcConjecture.NumberFields.RelativeDiscriminant.CalculusAtEmbedding
import AbcConjecture.NumberFields.RelativeDiscriminant.PolynomialConstants
import AbcConjecture.NumberFields.RelativeDiscriminant.RescaledProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.StagesPowerRatio
import AbcConjecture.NumberFields.RelativeDiscriminant.OnePlaceProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.StageDeductions
import AbcConjecture.NumberFields.RelativeDiscriminant.CoverProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.MonomialProductFormula
import AbcConjecture.NumberFields.RelativeDiscriminant.ChartChoice
import AbcConjecture.NumberFields.RelativeDiscriminant.ChartModel
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusChartEstimate
import AbcConjecture.NumberFields.RelativeDiscriminant.TorusInequality02
import AbcConjecture.NumberFields.HeightInequalities.Relative.RootCongruence
import AbcConjecture.NumberFields.HeightInequalities.Relative.ArcRoots
import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeBounds
import AbcConjecture.NumberFields.HeightInequalities.Relative.SlopeMinor
import AbcConjecture.NumberFields.HeightInequalities.Relative.PlacesOver
import AbcConjecture.NumberFields.HeightInequalities.Relative.RamificationSum
import AbcConjecture.NumberFields.HeightInequalities.Relative.CuspSum
import AbcConjecture.NumberFields.HeightInequalities.Relative.Symbols
import AbcConjecture.NumberFields.RelativeDiscriminant.TangentBasis
import AbcConjecture.NumberFields.RelativeDiscriminant.EtaleFormalArc
import AbcConjecture.NumberFields.RelativeDiscriminant.CoordinateElimination
import AbcConjecture.NumberFields.RelativeDiscriminant.ZeroDimensionalHeight
import AbcConjecture.NumberFields.RelativeDiscriminant.ArcsOrRelation
import AbcConjecture.NumberFields.RelativeDiscriminant.StateSystem
import AbcConjecture.NumberFields.RelativeDiscriminant.CoefficientHeight
import AbcConjecture.NumberFields.RelativeDiscriminant.LatticeBoundMonotone
import AbcConjecture.NumberFields.RelativeDiscriminant.DescentStep
import AbcConjecture.NumberFields.RelativeDiscriminant.EtaleDescent
import AbcConjecture.NumberFields.RelativeDiscriminant.ExponentialTowerBounds

namespace AbcNumberFields.Relative

theorem relative : (∀ r n, RelativeAt r n (relativeFactor r n) (relativeExp r n)) ∧ AbcRelative :=
  relative_of
    ⟨calcPowerOf, fieldLeaves, widePowerOf, stagesPowerOf, masterPowerOf, Parts.rationalPowerOf, coverPowerOf,
      monomialFormulaOf⟩
    ⟨chartChoiceOf, chartModelOf, torusInequalityOf_of_charts, torusOf⟩
    ⟨rootCongruenceOf, arcRootsOf, slopeBoundsOf, slopeMinorOf, placesOver, ramificationSum, cuspSum,
      Parts.rowBoundOf, Parts.slopeGainOf, symbolsOf⟩
    ⟨tangentBasis, etaleArc, nextStateOf, zeroStateOf, arcsOrRelationOf, stateSystem, coefficientHeight, gainMono,
      stepDownOf, descentOf, towerBounds⟩

theorem abcRelative : AbcRelative := relative.2

end AbcNumberFields.Relative
