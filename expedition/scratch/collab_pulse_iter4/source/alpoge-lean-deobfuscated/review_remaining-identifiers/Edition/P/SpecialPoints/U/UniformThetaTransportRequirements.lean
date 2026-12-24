/- Reading edition
Defines uniform requirements for dimension witnesses, auxiliary coordinate systems,
transformed theta functions, period model size and estimates indexed by auxiliary primes.
-/

import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.X
open PureShimura2
variable (F : ℕ → ℕ) (S : Scheme2)
def uniformDimensionWitnessBound := forAllBoundedDimensions F EffectiveStabilizerBounds.dimensionWitness
def uniformAuxiliaryCoordinateData : Prop := ∀ D n R, LatticeExpressionJoinBound.hasBoundedRepresentationData R D → D.n ≤ n → n ≤ R → EffectiveStabilizerBounds.uniformAuxiliaryCoordinateData S D n (F R)
def uniformThetaTransportBound := UniformlyBounded3 F (EffectiveStabilizerBounds.thetaTransportBound S)
def uniformPeriodModelSizeTransfer : Prop := ∀ D R, isBoundedDatum D R → Top.IsVariableOrZero D → SubdataAndModularForms.hasBoundedRepresentationData D → LatticeExpressionJoinBound.hasBoundedRepresentationData (F R) D
def UniformPrimeReductionWitnessBound : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], isBoundedDatum D R → Top.IsVariableOrZero D → 2 < r₀ → r₀ ≤ R → QuantitativeReduction.BoundedReductionWitnesses S D (F R) r₀
end PureShimuraBounds2.X
