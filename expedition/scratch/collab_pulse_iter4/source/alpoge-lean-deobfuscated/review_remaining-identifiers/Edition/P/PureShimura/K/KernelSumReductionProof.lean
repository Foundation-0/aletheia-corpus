/- Reading edition
Combines domain numerical bounds with auxiliary input to prove the separated kernel sum
bound using explicit square-site scaling constants.
-/

import P.PureShimura.S.SeparatedPointKernelSumBound
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.N.NumericalDomainAndReductionBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric
theorem kernel_sum_reduction_holds : KernelSumReduction := by
  intro hInput hExists hExtra n
  obtain ⟨c₀, hc₀, hN⟩ := hExists n
  set constK : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈constK⌉₊, by omega, ?_⟩
  apply sum_kernel_separated_le hInput hExtra n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil constK
  have h2 : ((⌈constK⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈constK⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith
end PureShimura2.SubdataAndModularForms
