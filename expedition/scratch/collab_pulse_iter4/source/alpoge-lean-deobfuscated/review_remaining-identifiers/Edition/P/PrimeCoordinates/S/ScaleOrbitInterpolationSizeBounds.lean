/- Reading edition
Bounds the upper scale by twice λ and derives eventual bounds on the grid radius,
interpolation index count, and admissible primes.
-/

module
public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeRationalReductionBounds
public import P.PrimeCoordinates.F.ForwardStepScaleAndSampleBounds

@[expose] public section
open Filter
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ForwardStep
variable [ArithmeticCore.Scales.logT]
theorem _root_.ArithmeticCore.Scales.upperScaleNN_le_two_mul {s : Sc} (h : 0 ≤ s.lam) (ht :
    1 ≤ (ArithmeticCore.Scales.tOfScale s)) : (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam :
    ℝ) ≤ 2 * s.lam := by
  have η₁ : (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [upperScaleNN, Real.coe_toNNReal', max_le_iff, upperWindow]
  exact ⟨by nlinarith, by positivity⟩
theorem _root_.ArithmeticCore.Scales.eventually_orbit_interpolation_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ r : ℕ,
        (r : ℝ) * s.exceptionRateNNReal 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.floorJPower C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.floorJPower C₀ + 1 ∧
      ∀ p : PrimeInDyadicInterval C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.floorJPower C₀ + 1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 80 60 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 16 52 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 8 20 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))
        (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 8 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (3 * C₀ + 1) 1 (ArithmeticCore.Scales.three_mul_add_one_le_T
        (C₀ : ℝ)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))]
    with s hScaleCondition2 hl h₁ h₂ h₃ hIndexJ hLogBound28 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [coe_exceptionRateNNReal pos.le, mul_assoc, exceptionRate_add_mul_pow pos 0 16, Sc.invLambdaPow, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.floorJPower C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.floorJPower C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.floorJPower C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.floorJPower C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left hScaleCondition2 (by positivity)).trans (by simpa using hLogBound28)
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.floorJPower C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.floorJPower C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact hIndexJ.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.floorJPower C₀ + 1 := low
    exact_mod_cast this
end AuxiliaryTheory.PrimeCoordinates.ForwardStep
