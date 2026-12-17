/- Reading edition
Proves a combined statement by feeding three supplied hypotheses into a prior estimate and
an auxiliary algebraic result, with the precise content depending on the undefined
predicates.
-/

import P.PureShimura.G.GaloisEquivariantTorusUnits
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.P.PowerOfTwoConstraintReduction
import P.PureShimura.G.GaloisTorusReduction
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
open Matrix LatticeModel LatticeModel.TriBits coordDiff
open Transfer4 (WeightedLieData)
open FiniteGrowthAlgebra.SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)
open LT.A (IsIntegralAutomorph)
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {l : ℕ} {D : Datum2} {𝔱 : RationalSubspace D.n} {H : WeightedLieData D.n l} {P : SquareMatrix D.n ℂ}
theorem combined_statement_holds2 : GaloisTorusConsequence :=
  fun w hMem hRel => PureShimuraBounds2.QuantitativeReduction.bound_of_pow_two_constraints (theta_ratio_statement w hMem hRel) (PureShimuraBounds2.FiniteGrowthAlgebra.effective_prime_bound_index33 w)
end PureShimura2.FrobeniusChartsAndTransfer.GaloisTorusUnits
