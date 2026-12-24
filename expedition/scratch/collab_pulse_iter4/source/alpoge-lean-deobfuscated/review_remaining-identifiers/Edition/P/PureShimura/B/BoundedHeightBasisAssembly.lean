/- Reading edition
Combines many analytic, arithmetic and functional transcendence hypotheses to prove the
bounded height basis statement, and records basic consequences of the uniform degree
bound.
-/

import P.PureShimura.B.BoundedRelationNormalization
import P.PureShimura.H.HeightFrameworkHypothesisAssembly
import P.PureShimura.U.UniformBasisChangeAssembly
import P.PureShimura.P.ProjectiveHeightInterpolationData

set_option autoImplicit false
namespace PureShimura2.FurtherProperties
open SubdataAndModularForms ModularFunctionBounds
theorem bounded_height_basis_of_hypotheses (lv : Siegel2.FrobeniusGradingExists) (a2 : Siegel2.SecondAuxIndex) (routing_lower_bound : Siegel2.GramDeterminantBounds) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (mu : FrobeniusChoiceStatement) (up : CongruenceLiftOfLevel) (hBoundedPoly : BoundedPolynomialForIntegrality)
    (saturation_eq_orbitSet : U.thetaAlgebraicityStatement) (hDim10 : coordinateDependenceTransfer) (hDivStep : holomorphicQuotientIsModular) (s1 : vanishingAtSmallPointsCriterion) (growthBound_scale : boundedPointVanishingCriterion) (hbMem : GradedRelations.AdaptedValuationEstimates) (shiftedCoordEval : ModularFunctionBounds.ModularApproximation) (fg : ProjectiveEmbeddingFromForms) (hStepBound19 : subdatumConstruction) (adic_lift_theorem : automorphyFactorPullback)
    (uniform_bound_assembly : approximableRestriction) (inner_frame_apply_eq_matrix_sum : ModularFunctionBounds.BoundedThetaSetupExists) (symplecticPeriodLift_holds : boundedFieldConstruction) (canonical_height_bound_proof : jacobianIdentity) (weight_basis_from_core_statements : jacobianPowerRepresentation2) (exceptionRateNNReal : FurtherProperties.boundedCoordinateWitness) (reduction_chain : FurtherProperties.BoxColumnHeightBound) (weight_basis_assembly : FurtherProperties.thetaRatioHeightBound) : FurtherProperties.boundedHeightBasis :=
  have bounded_projective_inverse_polynomials := GradedRelations.H.bounded_projective_inverse_polynomials cn height_bound_of_offdiag overflow_le_bucket_capacity hbMem hDim10 growthBound_scale shiftedCoordEval
  GradedRelations.H.liftWittFamily (Ab.H.global_construction_of_inputs hStepBound19 adic_lift_theorem uniform_bound_assembly cn mu inner_frame_apply_eq_matrix_sum symplecticPeriodLift_holds canonical_height_bound_proof weight_basis_from_core_statements reduction_chain weight_basis_assembly (IsFreeSeparatingTheta.H.transportModel lv a2 overflow_le_bucket_capacity cn hEntrywiseAnalytic mu exceptionRateNNReal up hBoundedPoly saturation_eq_orbitSet hDim10 hDivStep s1)
    (GradedRelations.H.tripleUltrafilter routing_lower_bound overflow_le_bucket_capacity mu up hBoundedPoly fg hDim10 growthBound_scale bounded_projective_inverse_polynomials W.Closure4.H.rel)) bounded_projective_inverse_polynomials
theorem HasBoundedRepresentative.to_combined_input {κ : Type} {B : ℝ} {x : κ → ℂ} (h : HasBoundedRepresentative B x) : W.HasBoundedRepresentative B x := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => (a.2 i).to_combined_input⟩⟩
theorem HasBoundedRepresentative.flagWeights_of_le {κ : Type} {B : ℝ} {x : κ → ℂ} (h : HasBoundedRepresentative B x) {n : ℕ} (l : B ≤ n) :
    x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 1 n) (s * x i) := ⟨h.1, h.2.imp fun _ a => ⟨a.1, fun i => P.flagWeights_of_le (a.2 i) l⟩⟩
end PureShimura2.FurtherProperties
