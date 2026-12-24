/- Reading edition
Defines a proposition stating that bounded fiber witnesses, term models for all data, and
Galois torus approximation together imply a further target consequence.
-/

import P.PureShimura.T.TermModelAndLocalLiftHypotheses
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EnvironmentLevelStructuralStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
def GaloisTorusConsequence : Prop := boundedFiberWitnesses → TermModelForAllData → GaloisEquivThetaRatios → FrameStabilizerApproximation
end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
