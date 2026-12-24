/- Reading edition
Combines scale growth and frame lifts to construct plain limit data, then assembles prime
selection, coordinate estimates and moment bounds into Frobenius system existence and
limit laws.
-/

import P.Arithmetic.L.LimitEstimatesAndPrimeSystemRequirementsPart2

noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly

theorem plain_limit_data_of_lifts_and_growth (hE : plainLimitDataFromFrameLifts) (hL : frameLiftsFromParameters) (hA : growthBoundsFromScaleThreshold) : plainLimitDataAboveThreshold := by
  intro A d c₀ M hc hM n J hJSpec
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J hJSpec
  have m1 : n ≤ hWMeasurable M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have hMeasureEq2 : 10 ≤ hWMeasurable M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have hMLe20 : M ≤ hWMeasurable M n := le_max_right _ _
  have hTwoLe25 : (2 : ℝ) ≤ (hWMeasurable M n : ℝ) := by exact_mod_cast (show 2 ≤ hWMeasurable M n by omega)
  have hCLe24 : c₀ ≤ (hWMeasurable M n : ℝ) := hM.trans (by exact_mod_cast hMLe20)
  have lifts := hL d c₀ hc n 10 (hWMeasurable M n) (exponentialParameterOffset M n) (hEq7 n) 2 J le_rfl m1 hMeasureEq2 hTwoLe25 hCLe24 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (exponentialParameterOffset M n) (parameterProductMaximum M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show tThreshold ≤ Real.log W.J
  rw [hW]
  exact h0

theorem good_system_of_prime_estimates (h : FrobeniusDataOfScaleEstimates) (i : primeCountToIntervalSelection) (ii : CoordApproximationOfCertificate) (hIntermediateInput : GramBoundsOfFiberIdentityEstimate) (lift2 : PrimeIntervalZetaLaws) (k : AckermannAndIntervalFirstMomentBounds)
    (w : primeCountLowerBound) (l : CenteredCoordApproxCertificateExistence) (c : fiberIdentityGramEstimate) : FrobeniusDataOfPrescribedSizes :=
  h (i w) (ii l) (hIntermediateInput c) lift2 k

theorem assemble_limit_estimate_laws (b1 : linearApproachMonotonicity) (b2 : linearApproachProduct) (first_index_card_le_two_pow_T : linearApproachSum) (first_construction_cost_le_size : linearApproachPower) (hSqrt2 : linearApproachSquareRoot) (hNatCast5 : linearApproachNatCast) (hFiniteSum2 : linearApproachFiniteSum)
    (m1 : mostPrimesMonotonicity) (hMeasureEq2 : mostPrimesConjunction) (hMLe20 : mostPrimesFiniteIntersection) (hTwoLe25 : mostPrimesExistence) (hCLe24 : mostPrimesOfUniversal) (hLogWeighted : mostPrimesOfLogWeightedBound)
    (hUnitCriterion : mostPrimesUnitCriterion) (hWLowerBound : plainLimitDataFromFrameLifts) (two_mul_dist_le_of_geodesics : frameLiftsFromParameters) (hFrameData4 : growthBoundsFromScaleThreshold) (relativeMass : FrobeniusDataOfScaleEstimates) (l1 : CenteredCoordApproxCertificateExistence)
    (routing_lower_bound : fiberIdentityGramEstimate) (hPrimeCount2 : primeCountLowerBound) (hScaleMoment : AckermannAndIntervalFirstMomentBounds) (e1 : primeCountToIntervalSelection) (e2 : CoordApproximationOfCertificate) (hExpEqPow2 : GramBoundsOfFiberIdentityEstimate) (hPenaltyBound : PrimeIntervalZetaLaws)
    (exists_bezout_on_zero_locus : frobeniusParameterErrorBounds) : limitEstimateLaws :=
  ⟨b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size, hSqrt2, hNatCast5, hFiniteSum2, m1, hMeasureEq2, hMLe20, hTwoLe25, hCLe24, hLogWeighted, hUnitCriterion, plain_limit_data_of_lifts_and_growth hWLowerBound two_mul_dist_le_of_geodesics hFrameData4, good_system_of_prime_estimates relativeMass e1 e2 hExpEqPow2 hPenaltyBound hScaleMoment hPrimeCount2 l1 routing_lower_bound, exists_bezout_on_zero_locus⟩

end ArithmeticCore.E
