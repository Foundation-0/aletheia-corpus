/- Reading edition
Shows that filtrations with Gaussian moment bounds eventually incur truncation error at
most λ⁻ᶜ when the cutoff satisfies the prescribed scale bounds.
-/

module
public import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
public import P.PrimeCoordinates.L.LiftedFiltrationEnergyFunctionals
public import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.G.GaussianEvenMomentBounds
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.G.GaussianTruncationAndFiltrationBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone
section Exact
variable {L : Type*} [CompleteValuedLattice L]
private theorem isBoundedBy_iff_step_bounds {z : Filtration2 L} {R : ℝ} : IsBoundedBy z R ↔ z.SupportedIn R :=
  ⟨fun h => ⟨fun _ ha => top_le_iff.1 (h.1.ge.trans (z.anti ha)), h.2⟩, fun h => ⟨h.low _ le_rfl, h.high⟩⟩
private theorem sq_excess_le_even_power {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    max (|t| - a) 0 ^ 2 ≤ a ^ 2 / a ^ (2 * k) * t ^ (2 * k) := by
  rw [← (even_two_mul k).pow_abs t]
  rcases le_or_gt |t| a with h | h
  · rw [max_eq_right (sub_nonpos.2 h), zero_pow two_ne_zero]
    positivity
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  calc max (|t| - a) 0 ^ 2 ≤ |t| ^ 2 := by
        gcongr
        exact max_le (by linarith) (abs_nonneg t)
    _ = a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * a ^ (2 * m)) := by field
    _ ≤ a ^ 2 / a ^ (2 * (1 + m)) * (|t| ^ 2 * |t| ^ (2 * m)) := by gcongr
    _ = _ := by ring
private theorem ceil_moment_factor_le_exp_neg {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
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
theorem _root_.ArithmeticCore.Scales.eventually_dist_truncate_le_rate (c : ℕ)
    (hBeLower2 : 4 * c + 1 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {L : Type} [CompleteValuedLattice L] (x : Filtration2 L) (a : ℝ≥0), HasGaussianEvenMomentBounds x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √(ArithmeticCore.Scales.tOfScale s) * norm2 x ≤ a → dist x (x.truncate2 a) ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (4 * c) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone] with s hScaleCondition2 ⟨ht, hl, hIndexJ⟩ hPowerComparison3 ⟨_, _, invLambdaPow, _⟩ L _ x a hx ha hσ
  clear hBeLower2
  have hLamPos : 0 < s.lam := by linarith
  have hJPos : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √(ArithmeticCore.Scales.tOfScale s) := by positivity
    have zero : x = 0 := normOf_eq_zero.1 (le_antisymm              (nonpos_of_mul_nonpos_right hσ root) (normOf_nonneg x))
    have range : IsBoundedBy x (0 : ℝ≥0) := zero ▸ ⟨Filtration2.step_const_of_le (by simp), fun _ => Filtration2.step_const_of_lt⟩
    rw [range.truncate_eq_self, dist_self]
    exact (invLambdaPow c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (invLambdaPow c).le two_ne_zero).1 ?_
  calc dist x (x.truncate2 a) ^ 2 ≤ a ^ 2 * (2 * ⌈(ArithmeticCore.Scales.tOfScale s)⌉₊ * norm2 x ^ 2 / a ^ 2) ^ ⌈(ArithmeticCore.Scales.tOfScale s)⌉₊ :=
        hx.dist_truncate_sq_le le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-(ArithmeticCore.Scales.tOfScale s)) := by
        gcongr
        exact ceil_moment_factor_le_exp_neg ht pos (normOf_nonneg x) hσ
    _ ≤ (s.lam ^ c) ^ 2 * s.J⁻¹ := mul_le_mul_of_nonneg_left (by
        rw [Real.exp_neg]; exact inv_anti₀ hJPos ((Real.log_le_iff_le_exp hJPos).1 hScaleCondition2)) (sq_nonneg _)
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hPowerComparison3
    _ = s.invLambdaPow c ^ 2 := by rw [Sc.invLambdaPow, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : EquivariantModel K}
end Model
end AuxiliaryTheory.PrimeCoordinates
