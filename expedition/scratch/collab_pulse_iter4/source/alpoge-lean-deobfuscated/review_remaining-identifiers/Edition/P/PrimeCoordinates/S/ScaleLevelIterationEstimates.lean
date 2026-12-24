/- Reading edition
Defines the accumulated iteration error and establishes geometric growth, ceiling
estimates, scaled and total error bounds, and a degree exponent for level iteration.
-/

module
public import P.PrimeCoordinates.L.LevelStepApproximationDescent
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleLevelStepDescent
public import P.PrimeCoordinates.L.LevelStepIterationAndErrorBudgets

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
theorem _root_.ArithmeticCore.Scales.eventually_mul_J_le_geometric_growth (C₁ : ℝ)
    [ArithmeticCore.Scales.Control (C₁ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, C₁ * s.J ≤ (5 / 3) ^ ⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊ := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_le_J C₁ (ArithmeticCore.Scales.le_T C₁),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hScaleCondition2 hC hIndexJ ht
  have hN : 4 * (ArithmeticCore.Scales.tOfScale s) ≤ ⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊ := by linarith [Nat.lt_floor_add_one (5 * (ArithmeticCore.Scales.tOfScale s))]
  have hExpHalf : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  calc C₁ * s.J ≤ s.J * s.J := by gcongr
    _ ≤ Real.exp ((ArithmeticCore.Scales.tOfScale s) + (ArithmeticCore.Scales.tOfScale s)) := by
        have e := (Real.log_le_iff_le_exp (by linarith)).1 hScaleCondition2
        rw [Real.exp_add]
        exact mul_le_mul e e (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ _ := by rw [Real.exp_nat_mul]; gcongr
theorem _root_.ArithmeticCore.Scales.eventually_ceil_pow_bounds {κ : ℕ} (hκ : 1 ≤ κ) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, 5 ≤ ⌈(ArithmeticCore.Scales.tOfScale s) ^ κ⌉₊ ∧ (ArithmeticCore.Scales.tOfScale s) ^ κ ≤ ⌈(ArithmeticCore.Scales.tOfScale s) ^ κ⌉₊ ∧
    (⌈(ArithmeticCore.Scales.tOfScale s) ^ κ⌉₊ : ℝ) ≤ 2 * (ArithmeticCore.Scales.tOfScale s) ^ κ := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_log 5 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s ht
  have h : 5 ≤ (ArithmeticCore.Scales.tOfScale s) ^ κ := ht.trans (le_self_pow₀ (by linarith) (by omega))
  exact ⟨by exact_mod_cast h.trans (Nat.le_ceil _), Nat.le_ceil _,
    by linarith [Nat.ceil_lt_add_one (show 0 ≤ (ArithmeticCore.Scales.tOfScale s) ^ κ by linarith)]⟩
def _root_.ArithmeticCore.Scales.iterErrorBudget (s : Sc) (κ : ℕ) (k r : ℝ) : ℝ :=
  (ArithmeticCore.Scales.invLogPow s) (κ + 5) + r * ((ArithmeticCore.Scales.invLogPow s) (κ + 6) + 2 * (ArithmeticCore.Scales.etaOfScale s) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / k + (ArithmeticCore.Scales.invLogPow s) (κ + 5))
theorem _root_.ArithmeticCore.Scales.eventually_scaled_iteration_error_le {n : ℕ} (hn : 0 < n) (κ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k r : ℝ, 0 < k → k ≤ 2 * (ArithmeticCore.Scales.tOfScale s) ^ κ →
    r ≤ 5 * (ArithmeticCore.Scales.tOfScale s) → k * (ArithmeticCore.Scales.iterErrorBudget s κ k r + (ArithmeticCore.Scales.invLogPow s) (κ + 6)) ≤ √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s)) := by
  filter_upwards [ArithmeticCore.Scales.eventually_sqrt_variance_bounds,
    ArithmeticCore.Scales.eventually_le_log ((928 * √n) ^ 2) (ArithmeticCore.Scales.sq_mul_sqrt_le_T n),
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone]
    with s ⟨hw, _⟩ hn' ht ⟨pos, anti, _⟩ k r hk hkBound7 hr
  have ht₀ : 0 < (ArithmeticCore.Scales.tOfScale s) := by linarith
  have hn₀ : 0 < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hu : (ArithmeticCore.Scales.tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have h₅ : k * (ArithmeticCore.Scales.invLogPow s) (κ + 5) ≤ 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 :=
    calc k * (ArithmeticCore.Scales.invLogPow s) (κ + 5) ≤ 2 * (ArithmeticCore.Scales.tOfScale s) ^ κ * (ArithmeticCore.Scales.invLogPow s) (κ + 5) := by gcongr; exact (pos _).le
      _ = 2 * ((ArithmeticCore.Scales.tOfScale s) * (ArithmeticCore.Scales.tOfScale s)⁻¹) ^ κ * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 := by rw [ArithmeticCore.Scales.invLogPow]; ring
      _ = 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 := by rw [mul_inv_cancel₀ ht₀.ne', one_pow, mul_one]
  have h₆ : k * (ArithmeticCore.Scales.invLogPow s) (κ + 6) ≤ 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 := le_trans (by gcongr; exact anti (by omega)) h₅
  have h₀ : 0 ≤ k * (ArithmeticCore.Scales.invLogPow s) (κ + 6) + 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2 * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) + k * (ArithmeticCore.Scales.invLogPow s) (κ + 5) := by
    have := pos (κ + 5)
    have := pos (κ + 6)
    positivity
  have hp : (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 4 ≤ (ArithmeticCore.Scales.tOfScale s)⁻¹ * (2 * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s))) :=
    calc (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 4 ≤ (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
      _ ≤ _ := by rw [sq]; gcongr; linarith
  have hp' : (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 ≤ (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 4 := pow_le_pow_of_le_one (by positivity) hu (by norm_num)
  calc k * (ArithmeticCore.Scales.iterErrorBudget s κ k r + (ArithmeticCore.Scales.invLogPow s) (κ + 6)) = k * (ArithmeticCore.Scales.invLogPow s) (κ + 5) + k * (ArithmeticCore.Scales.invLogPow s) (κ + 6) +
        r * (k * (ArithmeticCore.Scales.invLogPow s) (κ + 6) + 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2 * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) + k * (ArithmeticCore.Scales.invLogPow s) (κ + 5)) := by
        rw [ArithmeticCore.Scales.iterErrorBudget, show (ArithmeticCore.Scales.etaOfScale s) = (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2 from rfl]
        generalize (ArithmeticCore.Scales.tOfScale s)⁻¹ = u
        field_simp
        ring
    _ ≤ 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 + 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 + 5 * (ArithmeticCore.Scales.tOfScale s) * (2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 + 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2 * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) + 2 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5) := by
        gcongr
    _ = 4 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 5 + 20 * (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 4 + 10 * ((ArithmeticCore.Scales.tOfScale s)⁻¹ * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s))) := by field_simp; ring
    _ ≤ 58 * ((ArithmeticCore.Scales.tOfScale s)⁻¹ * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s))) := by linarith
    _ = √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s)) * (928 * √n / √(ArithmeticCore.Scales.tOfScale s)) := by
        rw [div_mul_div_comm, mul_assoc _ √(ArithmeticCore.Scales.tOfScale s), Real.mul_self_sqrt ht₀.le]
        field_simp
        ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le hn'))
theorem _root_.ArithmeticCore.Scales.eventually_total_iteration_error_le (a : ℕ) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k r : ℝ, (ArithmeticCore.Scales.tOfScale s) ^ (a + 3) ≤ k → 0 ≤ r → r ≤ 5 * (ArithmeticCore.Scales.tOfScale s) →
    r * (1 / k) ≤ 1 / 2 ∧ ArithmeticCore.Scales.iterErrorBudget s (a + 3) k r + r * (1 / k) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) ≤ (ArithmeticCore.Scales.invLogPow s) a := by
  filter_upwards [ArithmeticCore.Scales.eventually_sqrt_variance_bounds,
    ArithmeticCore.Scales.eventually_le_log 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_log_power_absorption 26 0 (a + 2) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s ⟨_, hw⟩ ht ⟨pos, anti, _⟩ hScaleCondition3 k r hk hr₀ hr
  have ht₀ : 0 < (ArithmeticCore.Scales.tOfScale s) := by linarith
  have hu : (ArithmeticCore.Scales.tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hk' : 1 / k ≤ (ArithmeticCore.Scales.invLogPow s) (a + 3) := by rw [ArithmeticCore.Scales.invLogPow, inv_pow, one_div]; gcongr
  have hk₀ : 0 ≤ 1 / k := one_div_nonneg.2 (le_trans (by positivity) hk)
  have hNonneg := (pos (a + 3)).le
  constructor
  · calc r * (1 / k) ≤ 5 * (ArithmeticCore.Scales.tOfScale s) * (ArithmeticCore.Scales.invLogPow s) 3 := by gcongr; exact hk'.trans (anti (by omega))
      _ = 5 / (ArithmeticCore.Scales.tOfScale s) ^ 2 := by rw [ArithmeticCore.Scales.invLogPow]; field_simp
      _ ≤ 5 / 4 ^ 2 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  · have next : ∀ b, a + 4 ≤ b → (ArithmeticCore.Scales.invLogPow s) b ≤ (ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.invLogPow s) (a + 3) := fun b hb => (anti hb).trans_eq (pow_succ' _ _)
    have hη : (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := pow_le_one₀ (show 0 ≤ (ArithmeticCore.Scales.tOfScale s)⁻¹ by positivity) hu
    have h₁ : 2 * (ArithmeticCore.Scales.etaOfScale s) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / k ≤ 2 * 1 * (ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.invLogPow s) (a + 3) := by
      rw [div_eq_mul_one_div]
      gcongr
    rw [pow_zero, mul_one] at hScaleCondition3
    calc ArithmeticCore.Scales.iterErrorBudget s (a + 3) k r + r * (1 / k) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) ≤ (ArithmeticCore.Scales.invLogPow s) (a + 3) + 5 * (ArithmeticCore.Scales.tOfScale s) * ((ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.invLogPow s) (a + 3) +
          2 * 1 * (ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.invLogPow s) (a + 3) + (ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.invLogPow s) (a + 3)) + 5 * (ArithmeticCore.Scales.tOfScale s) * (ArithmeticCore.Scales.invLogPow s) (a + 3) * (ArithmeticCore.Scales.tOfScale s)⁻¹ := by
          have := mul_le_mul_of_nonneg_left (add_le_add_three (next (a + 3 + 6) (by omega)) h₁
            (next (a + 3 + 5) (by omega))) hr₀
          unfold ArithmeticCore.Scales.iterErrorBudget
          refine add_le_add (add_le_add (anti (by omega)) (this.trans ?_)) ?_ <;> gcongr
      _ = 26 * (ArithmeticCore.Scales.invLogPow s) (a + 3) := by field_simp; ring
      _ ≤ (ArithmeticCore.Scales.invLogPow s) a := hScaleCondition3.trans (anti (by omega))
theorem _root_.ArithmeticCore.Scales.exists_iteration_degree_exponent (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (C₁ : ℝ) (c c' : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C₁ : ℝ)] (hBeLower2 : c + c' + 6 ≤ ArithmeticCore.Scales.logT.be) : ∃ M : ℕ, M = c + c' + 4 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
    s.lam ^ c + s.lam ^ c' + (ArithmeticCore.Scales.residueRatio s) * (n * (s.logSizeBound n C₀ + 1)) ≤ s.lam ^ M ∧
    ∀ j z r : ℝ, j ≤ n → 0 ≤ z → z ≤ C₁ * s.J → r ≤ 5 * (ArithmeticCore.Scales.tOfScale s) →
      (r + 1) * s.lam ^ M ≤ s.lam ^ (M + 1) ∧ (ArithmeticCore.Scales.residueRatio s) * j * z + (r + 1) * s.lam ^ M ≤ s.J ^ 2 / 2) := by
  refine ⟨c + c' + 1 + 2 + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_scaled_variance_bounds,
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (n * ((n + 4) * C₀ + 22)) 1 (ArithmeticCore.Scales.n_mul_bound_le_T n C₀) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 6 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J (4 * n * C₁) 1 (ArithmeticCore.Scales.four_mul_n_mul_le_T n C₁) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 (c + c' + 1 + 2 + 1 + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_J 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s ⟨σ₀, σ⟩ ⟨hScaleParam3, hΔ, _⟩ hn h6 hC hM ⟨ht, hLe3, _⟩ hIndexJ
  clear hBeLower2
  have hl : 2 ≤ s.lam := ht.trans hLe3
  rw [pow_one] at hn h6 hC
  refine ⟨?_, fun j z r hj hz hzJ hr => ?_⟩
  · have h₁ : n * (s.logSizeBound n C₀ + 1) ≤ s.lam := le_trans (by rw [mul_assoc]; gcongr; linarith) hn
    have h₂ : (ArithmeticCore.Scales.residueRatio s) * (n * (s.logSizeBound n C₀ + 1)) ≤ s.lam * s.lam :=
      mul_le_mul σ h₁ (mul_nonneg n.cast_nonneg (by linarith)) (by linarith)
    linarith [add_powers_le_power_sum_succ hl c c', add_powers_le_power_sum_succ hl (c + c' + 1) 2]
  · have h₁ : (r + 1) * s.lam ^ (c + c' + 1 + 2 + 1) ≤ s.lam ^ (c + c' + 1 + 2 + 1 + 1) := by
      rw [pow_succ' _ (c + c' + 1 + 2 + 1)]
      gcongr
      linarith
    have h₂ : (ArithmeticCore.Scales.residueRatio s) * j * z ≤ s.lam * n * (C₁ * s.J) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj σ₀) hz).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right σ n.cast_nonneg) hzJ hz (mul_nonneg (by linarith) n.cast_nonneg))
    have h₃ : 4 * n * C₁ * s.lam * s.J ≤ s.J * s.J := by gcongr
    exact ⟨h₁, by nlinarith⟩
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
