/- Reading edition
Verifies the eventual unit interval model and derives reciprocal bounds for the square
root of the dyadic scale and an upper bound for the scaled variance.
-/

module
public import P.PrimeCoordinates.G.GoodApproximationUnderPrimeFamiliesPart2
import P.PrimeCoordinates.W.WindowEnergyUnderLevelBounds
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleRegimePrimeApproximationPart2
public import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimatesPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
theorem _root_.ArithmeticCore.Scales.eventually_unitIntervalModel : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, UnitIntervalModel (ArithmeticCore.Scales.etaOfScale s) s.lam := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_log 3 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s ht hl
  have h : (ArithmeticCore.Scales.constT s)⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < (ArithmeticCore.Scales.constT s)⁻¹ := by positivity
  refine joinShiftedUnit (by change 0 < (ArithmeticCore.Scales.constT s)⁻¹ ^ 2; positivity) ?_ hl
  change (ArithmeticCore.Scales.constT s)⁻¹ ^ 2 < _
  nlinarith
theorem _root_.ArithmeticCore.Scales.eventually_sqrt_variance_bounds : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, (ArithmeticCore.Scales.constT s)⁻¹ / 2 ≤ √(dyadicScale (ArithmeticCore.Scales.etaOfScale s)) ∧ √(dyadicScale (ArithmeticCore.Scales.etaOfScale s)) ≤ (ArithmeticCore.Scales.constT s)⁻¹ := by
  filter_upwards [ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s h ht
  have h0 : 0 < (ArithmeticCore.Scales.constT s)⁻¹ := by positivity
  have e : (ArithmeticCore.Scales.etaOfScale s) = (ArithmeticCore.Scales.constT s)⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.variance_le_two⟩⟩
  have := h.hLowerLe
  rw [e] at this ⊢
  nlinarith
theorem _root_.ArithmeticCore.Scales.eventually_scaled_variance_bounds : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, 0 ≤ (1 + 3 / √(ArithmeticCore.Scales.constT s)) * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * dyadicScale (ArithmeticCore.Scales.etaOfScale s) ∧
    (1 + 3 / √(ArithmeticCore.Scales.constT s)) * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ s.lam := by
  filter_upwards [ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s h ht hl
  have h₁ : 1 ≤ √(ArithmeticCore.Scales.constT s) := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √(ArithmeticCore.Scales.constT s) ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [h.lamLower]
  have h₄ : 0 ≤ dyadicScale (ArithmeticCore.Scales.etaOfScale s) := by linarith [h.hLowerLe, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √(ArithmeticCore.Scales.constT s)) * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.variance_le_two, h.small]
    _ = s.lam := by ring
section interpolated
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants2 W n lam η)
end interpolated
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
