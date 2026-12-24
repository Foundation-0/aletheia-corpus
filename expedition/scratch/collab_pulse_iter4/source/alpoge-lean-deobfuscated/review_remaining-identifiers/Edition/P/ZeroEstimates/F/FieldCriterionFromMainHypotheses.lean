/- Reading edition
Uses unbounded limit data to obtain truncated kernel bounds for Frobenius shares, then
combines prime sum and Galois prime bounds to prove the zero-free criterion from the main
hypotheses.
-/

module
public import P.ZeroEstimates.M.MainHypothesesToUnboundedLimitData
public import P.ZeroEstimates.Q.QuantitativeMainBoundComponents
public import P.ZeroEstimates.P.PositivePathHypothesisHolds
public import P.ZeroEstimates.S.SieveBoundFromPositivePaths
public import P.ZeroEstimates.F.FromParameterizedToIntervalProfiles
public import P.ZeroEstimates.I.IntervalApproximantsFromScaleWindows
public import P.ZeroEstimates.S.SingleLayerMinimumAndSizeTransfer
public import P.ZeroEstimates.F.FromIntervalToBandApproximants
public import P.ZeroEstimates.I.InductiveDepthStepAssembly
public import P.ZeroEstimates.C.CombinedHeightFromIndependentRows
public import P.ZeroEstimates.P.PerturbationBoundFromAuxiliaryHypothesis
public import P.ZeroEstimates.S.SphereCapEstimates
public import P.ZeroEstimates.S.SmoothedPrimeBoundAssembly
public import P.ZeroEstimates.S.ShiftedPrimeSumUpgrade
public import P.ZeroEstimates.G.GaloisPrimeBoundConsequence
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2

theorem estimate_of_unbounded_limit_data (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : HasUnboundedLimitData L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → shareTruncatedKernelBound (frobeniusShare L) (splitPrimes L) δ := by
  have hBaseCondition : ParameterizedProfileApproximation L := sieveBound_of_positivePath (positivePathHypothesis_holds (L := L))
  have hValid : IntervalProfileApproximation L := derived_main hBaseCondition
  have hBandApprox : BandApproximantExists L := main_of_constant_bound (scaleWindowBound_of_indicatorBound L hValid)
  have hDepthStep : InductiveDepthStep L := quantitative_bound_of_three_estimates hValid (prime_estimate_of_reduction_estimate L hBaseCondition) hBaseCondition
  intro δ hDeltaLower3 hδ
  exact smoothed_prime_bound_of_hypotheses (L := L) hw hBandApprox hDepthStep (quantitative_estimate_of_height_bound (L := L) hBandApprox) (derived_from_shear (L := L) hBandApprox)
    (LowerBound.cap_estimates_of_band_approximant (L := L) hBandApprox) δ hDeltaLower3 hδ

theorem field_criterion_of_main_hypotheses (h : MainHypotheses) : dedekindZeroFreeRightOfHalf :=
  target_of_galois_prime_bounds fun L _ _ _ δ hDeltaLower3 hδ =>
    primeSumBound_of_weakBound (frobeniusShare_isShare L) hDeltaLower3 hδ.le
      (estimate_of_unbounded_limit_data L (unbounded_limit_data_of_hypotheses h L) δ hDeltaLower3 hδ)

end ZeroEstimates.Field.Quantitative2
