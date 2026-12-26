/- Reading edition
Defines the scale bounds 100 ≤ t and 100t² ≤ λ ≤ J, then derives estimates for inverse
powers, degree growth, and logarithms of shifted powers.
-/

module
public import P.PrimeCoordinates.M.ModularBoxesAndUniformIntegerApproximations
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeBoxLawApproximations
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
variable [ArithmeticCore.Scales.logT]
open MetricCone
structure _root_.ArithmeticCore.Scales.ScaleBounds3 (s : Sc) : Prop where
  t : 100 ≤ (ArithmeticCore.Scales.tOfScale s)
  lam : 100 * (ArithmeticCore.Scales.tOfScale s) ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem _root_.ArithmeticCore.Scales.eventually_scale_bounds : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
    ArithmeticCore.Scales.ScaleBounds3 s := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_log 100 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 100 2 (ArithmeticCore.Scales.le_T_of_le_million
        (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace ScaleBounds3
variable {s : Sc} (h : ArithmeticCore.Scales.ScaleBounds3 s)
include h
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.t_pos : 0 < (ArithmeticCore.Scales.tOfScale s) := by linarith [h.t]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_t_le_sq :
    100 * (ArithmeticCore.Scales.tOfScale s) ≤ (ArithmeticCore.Scales.tOfScale
    s) ^ 2 := by nlinarith [h.t]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_le_lam : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.hundred_mul_t_le_sq]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.one_le_height : 1 ≤ s.lam := by linarith [h.hundred_le_lam]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.eventually_lam_pos : 0 < s.lam := by linarith [h.hundred_le_lam]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.errorBound_pos (a : ℕ) : 0 < (ArithmeticCore.Scales.invLogPow s) a :=
    pow_pos (inv_pos.2 h.t_pos) a
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.exceptionRate_pos (c : ℕ) : 0 < s.invLambdaPow c :=
    pow_pos (inv_pos.2 h.eventually_lam_pos) c
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.errorBound_antitone {a b : ℕ} (hab : a ≤ b) :
    (ArithmeticCore.Scales.invLogPow s) b ≤ (ArithmeticCore.Scales.invLogPow s) a :=
  pow_le_pow_of_le_one (inv_pos.2 h.t_pos).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.exceptionRate_antitone {a b : ℕ} (hab : a ≤ b) : s.invLambdaPow b ≤ s.invLambdaPow a :=
  pow_le_pow_of_le_one (inv_pos.2 h.eventually_lam_pos).le (inv_le_one_of_one_le₀ h.one_le_height) hab
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.exceptionRate_le_one (c : ℕ) : s.invLambdaPow c ≤ 1 :=
    h.exceptionRate_antitone (Nat.zero_le c)
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.lam_mul_exceptionRate_one : s.lam * s.invLambdaPow 1 =
    1 := by rw [Sc.invLambdaPow, pow_one, mul_inv_cancel₀ h.eventually_lam_pos.ne']
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.t_pow_mul_errorBound_add (r a : ℕ) :
    (ArithmeticCore.Scales.tOfScale s) ^ r * (ArithmeticCore.Scales.invLogPow s) (a + r) =
    (ArithmeticCore.Scales.invLogPow s) a := by
  rw [ArithmeticCore.Scales.invLogPow, ArithmeticCore.Scales.invLogPow, pow_add, mul_left_comm, ← mul_pow,
      mul_inv_cancel₀ h.t_pos.ne', one_pow, mul_one]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_errorBound_succ_le (a : ℕ) :
    100 * (ArithmeticCore.Scales.invLogPow s) (a + 1) ≤ (ArithmeticCore.Scales.invLogPow s) a := by
  rw [← h.t_pow_mul_errorBound_add 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.errorBound_pos _).le
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_errorBound_le_of_lt {a b : ℕ} (hab : a < b) :
    100 * (ArithmeticCore.Scales.invLogPow s) b ≤ (ArithmeticCore.Scales.invLogPow s) a :=
  le_trans (mul_le_mul_of_nonneg_left (h.errorBound_antitone hab) (by norm_num)) (h.hundred_mul_errorBound_succ_le a)
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_errorBound_le_one {a : ℕ} (ha : 0 < a) :
    100 * (ArithmeticCore.Scales.invLogPow s) a ≤ 1 := h.hundred_mul_errorBound_le_of_lt ha
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.twice_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b :=
    pow_le_pow_right₀ h.one_le_height hab
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_lam_pow_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.hundred_le_lam (pow_pos h.eventually_lam_pos a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.twice_pow_le hab
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.one_le_lam_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_height
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.add_lam_pow_le_of_lt {a b m : ℕ} (ha : a < m) (hb : b < m) :
    s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.hundred_mul_lam_pow_le_of_lt ha, h.hundred_mul_lam_pow_le_of_lt hb, h.one_le_lam_pow m]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.hundred_mul_lam_mul_t_sq_le_lam_sq : 100 * (s.lam *
    (ArithmeticCore.Scales.tOfScale s) ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lam_pos]
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.J_le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_height.trans h.J) three_ne_zero
theorem _root_.ArithmeticCore.Scales.ScaleBounds3.J_le_twice_sq : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.one_le_height]
end ScaleBounds3
theorem _root_.ArithmeticCore.Scales.eventually_log_pow_add_two_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) :
        ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k ≤ m,
    400 * Real.log (s.baseSizeBound n C₀ ^ k + 2 : ℕ) ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 := by
  filter_upwards [ArithmeticCore.Scales.eventually_size_and_log_bounds n h,
    ArithmeticCore.Scales.eventually_le_log (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (ArithmeticCore.Scales.four_hundred_mul_le_T n C₀ hm),
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.baseSizeBound n C₀ := by
    have := Real.log_le_self (x := s.baseSizeBound n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSizeBound at this
    linarith
  have hOneLePow : (1 : ℝ) ≤ s.baseSizeBound n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.baseSizeBound n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.baseSizeBound n C₀ ^ (m + 1) :=
    calc ((s.baseSizeBound n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.baseSizeBound n C₀ * s.baseSizeBound n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.baseSizeBound n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.baseSizeBound n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSizeBound n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSizeBound
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.tOfScale s))) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * (ArithmeticCore.Scales.tOfScale s) := by ring
    _ ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 := by rw [sq]; gcongr
theorem _root_.ArithmeticCore.Scales.eventually_one_le_base (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, 1 ≤ s.baseSizeBound n C₀ := by
  filter_upwards [ArithmeticCore.Scales.eventually_size_and_log_bounds n h,
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSizeBound, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end AuxiliaryTheory.PrimeCoordinates.ImportedChain
