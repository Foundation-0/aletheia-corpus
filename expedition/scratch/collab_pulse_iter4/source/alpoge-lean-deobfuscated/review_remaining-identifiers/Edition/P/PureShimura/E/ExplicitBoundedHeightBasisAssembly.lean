/- Reading edition
Combines many previously stated inputs, including theta height, scaled column and action
bounds, to prove the explicit bounded height basis statement for spanning coordinates.
-/

import P.PureShimura.B.BoundedHeightBasisAssembly
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitUniformBasisChangeTheorems
import P.PureShimura.C.CombinedExponentBounds
import P.PureShimura.P.PowerBoundArithmeticAndAssembly
import P.PureShimura.E.ExplicitExponentChainAssembly
import P.PureShimura.E.EffectiveRelationBoundStatement
import P.PureShimura.G.GlobalConstructionToExplicitBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
namespace PureShimura2.FurtherProperties
open SubdataAndModularForms ModularFunctionBounds
theorem bounded_height_basis_explicit_of_inputs (lv : PureShimuraBounds2.WeightedTensor.FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (routing_lower_bound : Siegel2.GramDeterminantBounds) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (mu : nearIntegerCongruenceMembership) (up : periodMapEquivariance) (hBoundedPoly : automorphicFormGrowthBound)
    (saturation_eq_orbitSet : U.thetaQuotientRationalityStatement) (hDim10 : InvariantFormDimensionBound) (hDivStep : holomorphicQuotientIsModular) (s1 : SmallPointVanishingCriterion) (growthBound_scale : GaloisPointVanishingCriterion) (hbMem : GradedRelations.GaloisLiftOrbitCount) (shiftedCoordEval : ModularFunctionBounds.vanishingCutoffAgreementExplicit) (fg : ProjectiveEmbeddingFromForms) (hStepBound19 : subdatumConstructionExplicit) (adic_lift_theorem : automorphyFactorPullbackExplicit)
    (uniform_bound_assembly : approximableRestrictionExplicit) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (symplecticPeriodLift_holds : boundedFieldConstructionExplicit) (canonical_height_bound_proof : periodImagDetFactorIdentity) (weight_basis_from_core_statements : jacobianPowerRepresentationExplicit) (exceptionRateNNReal : FurtherProperties.thetaHeightLevelChangeBound) (reduction_chain : FurtherProperties.thetaCharScaledColumnBound) (weight_basis_assembly : FurtherProperties.thetaRatioActionHeightBound) : FurtherProperties.boundedHeightBasisExplicit :=
  have hHAux := GradedRelations.H.bounded_inverse_polynomials_holds cn height_bound_of_offdiag overflow_le_bucket_capacity hbMem hDim10 growthBound_scale shiftedCoordEval
  GradedRelations.H.explicit_bound_of_global_construction (Ab.H.further_properties_assembly hStepBound19 adic_lift_theorem uniform_bound_assembly cn mu inner_frame_apply_eq_matrix_sum symplecticPeriodLift_holds canonical_height_bound_proof weight_basis_from_core_statements reduction_chain weight_basis_assembly (IsFreeSeparatingTheta.H.further_properties_of_inputs lv a2 overflow_le_bucket_capacity cn hEntrywiseAnalytic mu exceptionRateNNReal up hBoundedPoly saturation_eq_orbitSet hDim10 hDivStep s1)
    (GradedRelations.H.height_framework_assembly routing_lower_bound overflow_le_bucket_capacity mu up hBoundedPoly fg hDim10 growthBound_scale hHAux W.Closure4.H.bounded_relation_effective)) hHAux
end PureShimura2.FurtherProperties
