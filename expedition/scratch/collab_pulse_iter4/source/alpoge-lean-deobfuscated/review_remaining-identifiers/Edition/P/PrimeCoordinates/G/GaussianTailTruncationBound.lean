/- Reading edition
Proves an elementary exponential bound for moment ratios. It then shows that along the
scale filter, filtrations with Gaussian moments lie within an inverse-power distance of
their truncation at large levels.
-/

import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.G.GaussianEvenMomentBounds
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.G.GaussianTruncationAndFiltrationBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scale3.logT]
open MetricCone
section Exact
variable {L : Type*} [CompleteValuedLattice L]
private theorem ceil_moment_factor_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ)
    (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem _root_.ArithmeticCore.Scale3.eventually_dist_truncate_le_rate (c : ℕ)
    (hBeLe2 : 4 * c + 1 ≤ ArithmeticCore.Scale3.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter,
        ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0), HasGaussianEvenMomentBounds x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(ArithmeticCore.Scale3.tOfScale s) * norm2 x ≤ a → dist x (x.truncate2 a) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scale3.eventually_log_J_le,
    ArithmeticCore.Scale3.eventually_scale_pos,
    ArithmeticCore.Scale3.eventually_mul_lambda_pow_le_J 1 (4 * c) (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_invPowers_pos_antitone] with s hEventually77 ⟨ht, hl, hIndexJ⟩ hPowerComparison3 ⟨_, _, invLambdaPow, _⟩ L _ x a hx ha hσ
  clear hBeLe2
  have hLamPos : 0 < s.lam := by linarith
  have hJPos : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(ArithmeticCore.Scale3.tOfScale s) := by positivity
    have zero : x = 0 := normOf_eq_zero.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root)
        (normOf_nonneg x))
    have range : IsBoundedBy x (0 : ℝ≥0) := zero ▸
        ⟨Filtration2.step_const_of_le (by simp), fun _ => Filtration2.step_const_of_lt⟩
    rw [range.truncate_eq_self, dist_self]
    exact (invLambdaPow c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (invLambdaPow c).le two_ne_zero).1 ?_
  calc dist x (x.truncate2 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(ArithmeticCore.Scale3.tOfScale s)⌉₊ * norm2 x ^ 2 /
        a ^ 2) ^ ⌈(ArithmeticCore.Scale3.tOfScale s)⌉₊ :=
        hx.dist_truncate_sq_le le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(ArithmeticCore.Scale3.tOfScale s)) := by
        gcongr
        exact ceil_moment_factor_le_exp_neg ht pos (normOf_nonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJPos ((Real.log_le_iff_le_exp hJPos).1 hEventually77)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hPowerComparison3
    _ = s.invLambdaPow c ^ 2 := by rw [Sc.invLambdaPow, inv_pow]; field
end Exact
end AuxiliaryTheory.PrimeCoordinates
