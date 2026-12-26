/- Reading edition
Combines realization, theta representation, comparison, orbit, and level-choice inputs to
prove that special images have bounded definable complexity, with the twice-iterated
growth function as the bound.
-/

import P.SpecialSubvarieties.H.HBranchStatementInterfaces
import P.SpecialSubvarieties.A.AckermannGrowthIterateBounds
import P.SpecialPoints.I.IteratedScaleMonotonicity

set_option autoImplicit false
namespace ShimuraComponentBounds.H
open PureShimura2 PureShimuraBounds2
def DoubleIteratedImageBound : Prop := ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → PureShimuraBounds2.AdaptedPolynomialBasis F → LatticeExpressionJoinBound.BoundedSubdatumBasis F → ValuationMatrixBounds.DefinableBasicSetsAtPeriodPoints F → ThetaChartSetup.TorsionEmbeddingInputs F → ThetaChartSetup.CanonicalThetaValueBounds F S → WeaklySpecialComplexity (hxPolar (hxPolar F)) S
theorem special_image_bound_of_inputs (subdomain_realization_holds : SubdatumRealization) (siegel_height_statement_assembly : ThetaProductRepresentation) (cmp : HolomorphicCoordinateHeightComparison) (con : boundedRepresentatives) (auxStep4 : OrbitCountingStatement) (reductionStep2 : nearbyFixedPointAssembly) (tgt : LevelChoiceFromAdaptedBasis) (h : SpecialImageBoundAssembly) (lm : RationalPeriodMapAtLevel)
    (hMixedModel : MixedCoordinateModels.ClosedPullbackFromCombinedDomain 8) (coordinate_comparison_holds : MixedCoordinateModels.CoordinateComparisonAndActionGraphs 8) (controlledTensor : ThetaCoordinateBounds.CompactProjectiveRealization) (bounded_projective_closure_reduction : ThetaCoordinateBounds.BoundedProjectiveClosure) (relation_consequence_of_bounds : Ackermann2.MinimalSubspaceSpanBound) (hTagSpec : Ackermann2.uniformSiegelLevelEstimates) (hThetaField : Ackermann2.thetaFieldBoundFromCommutingSpan) (height_of_polynomial_bound : Ackermann2.algebraicBoundFromFieldAndHeight) : DoubleIteratedImageBound :=
  fun F S g n r s d q v => h cmp con lm hMixedModel coordinate_comparison_holds _ S (ground_iterate99 g) (J.explicit_inequalities_mono n fun R _ => iterate_mono_count (m := 1) (n := 99) g (by decide) R)
    (auxStep4 subdomain_realization_holds F S g n r s d) (reductionStep2 siegel_height_statement_assembly controlledTensor bounded_projective_closure_reduction relation_consequence_of_bounds hTagSpec hThetaField height_of_polynomial_bound F S g n q v) (tgt F g r)
end ShimuraComponentBounds.H
