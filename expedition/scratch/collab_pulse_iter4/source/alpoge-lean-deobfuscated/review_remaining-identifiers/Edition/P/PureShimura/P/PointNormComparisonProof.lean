/- Reading edition
Combines torus parametrization, transfer, dimension formula, finiteness and boundary
hypotheses to prove the explicit comparison of form norms at a point with norms at nearby
fixed points.
-/

import P.PureShimura.N.NearbyMaximumComparisonPrinciple
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.SpecialPoints.U.UniformSpreadGainStatement
import P.PureShimura.U.UniformisationStatementVariants
import P.PureShimura.E.ExplicitModularApproximationStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds
open Matrix Complex
open W hiding forAllCoordinateEmbeddings hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open SubdataAndModularForms hiding BoundedThetaSetupExists ModularApproximation existsGradedFamily boundedHeightBasis uniformFromCore boundedSubdatumTransfer
theorem point_norm_comparison_explicit_holds (uniformSpreadGain_holds : PureShimuraBounds2.W.LocalChart.UniformSpreadGainStatement) (hTR : HasPairedFlagTransfer) (hStep59 : ModelDimensionFormula) (hFI : EmbeddingConjugacy) (hGenericPair : IsGenericPair) (hBC : CenterConfigurationExplicitStatement) (hHK : DomainTransitionExplicitStatement) : pointNormComparisonExplicit := fun D₀ y₀ t₀ c n => .up (.ofA (j := 892)
  ((maxComparison_of_inputs hTR hStep59 hFI hGenericPair hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨PureShimuraBounds2.A 892 R, le_refl (PureShimuraBounds2.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f hFProp hf i =>
    PureShimuraBounds2.W.LocalChart.local_chart_bound_of_transition uniformSpreadGain_holds (PureShimuraBounds2.WeightedTensor.datum_bound_iff.1 s.1.1.1) s.2.1 hBC hHK c (PureShimuraBounds2.WeightedTensor.vector_bound_iff_bounded_coords.1 s.1.2.1) (fun i => PureShimuraBounds2.WeightedTensor.matrix_bound_iff_entries_height.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f hFProp hf⟩⟩)
end PureShimura2.ModularFunctionBounds
