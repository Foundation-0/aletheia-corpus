/- Reading edition
Establishes that the unit interval model eventually holds and that the scaled variance
expression eventually lies between zero and the scale parameter λ.
-/

import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.G.GoodApproximationAndProjectionBounds
import P.PrimeCoordinates.L.LevelStepRenamingAndVarianceBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scale3.logT]
open MetricCone
theorem _root_.ArithmeticCore.Scale3.eventually_unitIntervalModel : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter,
    WindowScaleBounds (ArithmeticCore.Scale3.etaOfScale s) s.lam := by
  filter_upwards [ArithmeticCore.Scale3.eventually_le_log 3 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 0 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))] with s ht hl
  have h : (ArithmeticCore.Scale3.tOfScale s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (ArithmeticCore.Scale3.tOfScale s)⁻¹ := by positivity
  refine windowScaleBounds_of_lt_quarter (by change 0 < (ArithmeticCore.Scale3.tOfScale s)⁻¹ ^ 2; positivity) ?_ hl
  change (ArithmeticCore.Scale3.tOfScale s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.ArithmeticCore.Scale3.eventually_scaled_variance_bounds : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, 0 ≤
    (1 + 3 / √(ArithmeticCore.Scale3.tOfScale s)) * lo (ArithmeticCore.Scale3.etaOfScale s) s.lam * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) ∧
    (1 + 3 / √(ArithmeticCore.Scale3.tOfScale s)) * lo (ArithmeticCore.Scale3.etaOfScale s) s.lam * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) ≤
        s.lam := by
  filter_upwards [ArithmeticCore.Scale3.eventually_unitIntervalModel,
    ArithmeticCore.Scale3.eventually_le_log 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_le_lambda 0 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(ArithmeticCore.Scale3.tOfScale s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(ArithmeticCore.Scale3.tOfScale s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (ArithmeticCore.Scale3.etaOfScale s) s.lam := by linarith [h.lamLower]
  have h₄ : 0 ≤ windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) := by linarith [h.hLowerLe, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(ArithmeticCore.Scale3.tOfScale s)) * lo (ArithmeticCore.Scale3.etaOfScale s) s.lam * windowLogWidth (ArithmeticCore.Scale3.etaOfScale s) ≤
        (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.windowLogWidth_le, h.small]
    _ = s.lam := by ring
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
