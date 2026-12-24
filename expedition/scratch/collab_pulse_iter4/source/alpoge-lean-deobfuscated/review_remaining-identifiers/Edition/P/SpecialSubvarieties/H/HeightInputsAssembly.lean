/- Reading edition
Combines analytic, Hermitian, torsion and integral descent inputs with level and lattice
hypotheses to derive the height stage statement of the overall finiteness argument.
-/

import P.SpecialSubvarieties.I.IteratedSpecialImageBound
import P.SpecialSubvarieties.M.MinimalPrimeComplexityBound
import P.SpecialSubvarieties.A.AdmissibleSubdomainRealization
import P.SpecialPoints.H.HomogeneousEvaluationAndProductBounds
import P.PureShimura.W.WeightBoundedAutomorphyFactors
import P.SpecialSubvarieties.S.SpecialImageAssemblyProof
import P.SpecialSubvarieties.S.SpecialSubvarietyOrbitImageBound
import P.SpecialSubvarieties.L.LevelBoundedSubdatumChoiceProof
import P.SpecialSubvarieties.B.BoundedOrbitImageDefinability

set_option autoImplicit false
namespace ShimuraComponentBounds.H
open PureShimura2 MixedShimura3 PureShimuraBounds2
theorem htSpec (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (lp : LinearGroup.productCompat) (d : FormCharacterization) (tr : frameTransportUnderBasisChange) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) (nu : HasLocalProductExpansion.NumericalBounds)
    (hgZero2 : ZilberPink3.UniformThetaBoundsAndRelations) (eq : ZilberPink3.BoundedThetaChartEquations) (ht : ZilberPink3.BoundedLieOrbitEquations) (lm : RationalPeriodMapAtLevel) (hMixedModel : MixedCoordinateModels.ClosedPullbackFromCombinedDomain 8) (coordinate_comparison_holds : MixedCoordinateModels.CoordinateComparisonAndActionGraphs 8) (defectIdeal : K.LatticeIndexBound) (cl : ThetaCoordinateBounds.SchemeClassFromZeroBound) (controlledTensor : ThetaCoordinateBounds.CompactProjectiveRealization)
    (bounded_projective_closure_reduction : ThetaCoordinateBounds.BoundedProjectiveClosure) (scaleChain : Ackermann2.UniformProjectionAndSpanExponentBound) (relation_consequence_of_bounds : Ackermann2.MinimalSubspaceSpanBound) (hTagSpec : Ackermann2.uniformSiegelLevelEstimates) (hThetaField : Ackermann2.thetaFieldBoundFromCommutingSpan) (height_of_polynomial_bound : Ackermann2.algebraicBoundFromFieldAndHeight) : DoubleIteratedImageBound :=
  special_image_bound_of_inputs SubdomainRealization.subdomain_realization_holds (LinearGroup.ResidueSubspaceFamily.siegel_height_statement_assembly a.G.f.hSecondAux2 a.G.f.hLocalLogApprox hSum8 hMem8 coordForm x.height_condition_of_subgroup_vanishing x.lv) (PeriodDomainPowers.composeLeft a.G.f.hNSucc a.G.f.hFieldInput defectIdeal) (BoundedRepresentativesProof.localPairing a.b.hMLeB2 hgZero2 eq ht height_of_polynomial_bound)
    (IntegralSpansAndAdjointDegrees.assembly_of_lie_inputs x) (HomogeneousEvaluationBounds.combined_bound_of_structural_inputs hgZero2 x.lv x.holomorphic_axioms_of_frame nu cl) (LevelChoiceProof.secondary_main a x d tr scaleChain) (RationalSlTwoWeights.special_image_bound_assembly a x lp) lm hMixedModel coordinate_comparison_holds controlledTensor bounded_projective_closure_reduction relation_consequence_of_bounds hTagSpec hThetaField height_of_polynomial_bound
end ShimuraComponentBounds.H
