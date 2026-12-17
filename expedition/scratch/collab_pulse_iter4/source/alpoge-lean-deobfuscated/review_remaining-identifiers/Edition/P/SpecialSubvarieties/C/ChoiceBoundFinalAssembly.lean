/- Reading edition
Combines Hermitian lifts, mask indices, theta bounds, growth functions and congruence-lift
hypotheses to prove the iterated choice bound for any growth function.
-/

import P.SpecialSubvarieties.U.UniformCongruenceLiftChoices
import P.SpecialSubvarieties.I.IteratedGrowthStatement
import P.SpecialPoints.P.PeriodAndThetaTransferConditions

set_option autoImplicit false
namespace ShimuraComponentBounds.choices
open MixedShimura3
theorem choice_bound_assembled (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (shiftedVertexProduct : MixedShimura2.periodMatrix3.CoordinateProductAndLevelCompatibility) (hRelation3 : ZilberPink3.UniformThetaBoundsAndRelations) (hOptimal7 : MixedShimura2.growthFunctionExists 9) (algebraic_height_properties : PureShimuraBounds2.K.algebraicHeightProperties) (convex_on : PureShimuraBounds2.B.ApproximableFamilyFromKillingTrace)
    (defectIdeal : PureShimuraBounds2.B.LatticeIndexBound) (mul : PureShimuraBounds2.B.GradingLevelBounds) (sp : PureShimuraBounds2.Ackermann2.uniformCongruenceLiftBound) (F : ℕ → ℕ) (hAck : PureShimuraBounds2.MonotoneWithAckermannLowerBound F) : ThetaSubgroupExists (PureShimuraBounds2.hxPolar F) :=
  choice_bound_of_congruence_lift a x pt shiftedVertexProduct hRelation3 algebraic_height_properties convex_on defectIdeal mul sp hAck (EffectiveIndex.iterated_statement_holds a x algebraic_height_properties hOptimal7 F hAck)
end ShimuraComponentBounds.choices
