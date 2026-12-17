/- Reading edition
Proves reduction-theory bounds giving a small integral basis and orbit separation
estimates for congruence subgroup elements with explicit polynomial constants.
-/

import P.PureShimura.R.ReducedBasesAndDisplacementBounds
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
open Metric
theorem reduction_theory_bounds_holds : ReductionTheoryBounds := by
  unfold ReductionTheoryBounds uniformDiscriminantStatement
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have hXNonneg : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hZNonneg : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := exists_reduced_basis_hodge_bound N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ hGammaProp h3
    have hHeightNonneg : 0 ≤ domainSeparation D y (act2 γ y) := hodge_pairing_self_nonneg D hT.1 _
    constructor
    · have h := displacement_lower_bound N D X hn hS hX M Z y hT γ hγ hGammaProp h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) hHeightNonneg)
    · have h := level_le_displacement_bound N D X hn hS hX M Z y hT γ hγ hGammaProp
      refine h.trans ?_
      have hOneLeOneAddDisplacement : (1 : ℝ) ≤ 1 + domainSeparation D y (act2 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ hOneLeOneAddDisplacement (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end PureShimura2.SubdataAndModularForms
