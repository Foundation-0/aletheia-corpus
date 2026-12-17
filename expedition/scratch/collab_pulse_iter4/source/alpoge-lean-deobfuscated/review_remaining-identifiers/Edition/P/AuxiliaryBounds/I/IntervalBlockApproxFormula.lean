/- Reading edition
Unfolds the interval block approximation of a prime-power approximation as an explicit
clipped combination of three iterated threshold bounds evaluated at auxiliary structures.
-/

module
public import P.ZeroEstimates.P.PrimePowerGainLogContinuity
public import P.ZeroEstimates.P.PrimePowerGainScaleChoices
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
public import P.AuxiliaryBounds.R.RampDefectProfileHypothesis

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem PrimePowerApproximation.intervalBlockApprox_eq (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (baseLeft baseRight upperLeft upperRight lowerLeft lL : ℝ) (i : ℕ) (μ : ℝ) :
    PrimePowerApproximation.intervalBlockApprox j de e baseLeft baseRight upperLeft upperRight lowerLeft lL i μ =
      max (min (4 * max (ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain baseLeft baseRight μ) e ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold PrimePowerApproximation.intervalBlockApprox
  set x := ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain baseLeft baseRight μ) e ((4 * j + 2) ^ 3) i - ThresholdIteration.thresholdIterate 1 0 ((4 * j + 2) ^ 3) j with hxDef
  set B := min (20 / de * ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain upperLeft upperRight μ) e ((4 * j + 2) ^ 3) i) 1 with hSumEq17
  set C := min (20 / de * ThresholdIteration.thresholdIterate (PrimePowerApproximation.thresholdGain lowerLeft lL μ) e ((4 * j + 2) ^ 3) i) 1 with hCEq
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end ZeroEstimates
