/- Reading edition
Collects eventual estimates along the scale regime filter covering variance, bounded
fibres of successor casts, logarithmic budgets, prime power sizes, budget ratios,
exception rates and square-root error terms.
-/

module
public import P.PrimeCoordinates.T.TowerShiftConditionsAndBudgets
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeRationalReductionBounds
public import P.PrimeCoordinates.C.ContractionScaleAndBudgetBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EventMeasure
variable [ArithmeticCore.Scales.logT]
open MetricCone
theorem _root_.ArithmeticCore.Scales.eventually_variance_and_scale_le : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, windowLogWidth (ArithmeticCore.Scales.etaOfScale s) ≤ 1 / 100 ∧ (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_log 10 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s ht hl
  have h₀ : 0 ≤ (ArithmeticCore.Scales.etaOfScale s) := sq_nonneg _
  have h₁ : (ArithmeticCore.Scales.etaOfScale s) ≤ 1 / 100 :=
    calc (ArithmeticCore.Scales.etaOfScale s) ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(dyadicScale_le_self h₀ (by linarith)).trans h₁, ?_⟩
  rw [upperScaleNN, Real.coe_toNNReal _ (by unfold upperWindow; positivity), upperWindow]
  nlinarith
theorem _root_.ArithmeticCore.Scales.eventually_cast_succ_frequency_bound {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J,
    HasBoundedFibers (castSuccIndex (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.floorJPower C₀)) s.J⁻¹ := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hIndexJ p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (sq_le_good_prime h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.floorJPower C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.floorJPower C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.floorJPower C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.floorJPower C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.floorJPower C₀ + 1 : ℕ) / (2 * s.J) + (s.floorJPower C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast cast_succ_fiber_card_le _ _ _ c) card
theorem _root_.ArithmeticCore.Scales.eventually_log_budget_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hm : k ≤ 2 * n + 51) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k' ≤ k,
    100 * Real.log (s.budget n C₀ k') ≤ (ArithmeticCore.Scales.tOfScale s) ^ 3 := by
  filter_upwards [ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_le_log (100 * (k * ((n + 4) * C₀ + 21) + 2)) (ArithmeticCore.Scales.hundred_mul_le_T n C₀ hm),
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s ⟨_, hD, _⟩ ht h1 hIndexJ k' hk
  have base : (1 : ℝ) ≤ s.baseSizeBound n C₀ := (one_le_pow₀ hIndexJ).trans (Nat.le_ceil _)
  have house_pow_le2 : (1 : ℝ) ≤ (s.baseSizeBound n C₀ : ℝ) ^ k := one_le_pow₀ base
  have hLogThreeLeTwo : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.budget n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * (ArithmeticCore.Scales.tOfScale s) :=
    calc Real.log (s.budget n C₀ k') ≤ Real.log (3 * (s.baseSizeBound n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.budget]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSizeBound n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSizeBound]
      _ ≤ 2 * (ArithmeticCore.Scales.tOfScale s) + k * (((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.tOfScale s)) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * (ArithmeticCore.Scales.tOfScale s) := by linarith
    _ ≤ (ArithmeticCore.Scales.tOfScale s) * (ArithmeticCore.Scales.tOfScale s) := by gcongr
    _ ≤ (ArithmeticCore.Scales.tOfScale s) ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem _root_.ArithmeticCore.Scales.eventually_log_prime_power_le (n C₀ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (n * (C₀ + 1)) 1 (ArithmeticCore.Scales.n_mul_succ_le_T n C₀) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s hScaleCondition2 hl ⟨ht, _, hIndexJ⟩ p
  have hTwoLeJ : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (ArithmeticCore.Scales.tOfScale s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ ≤ (C₀ + 1) * (ArithmeticCore.Scales.tOfScale s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hScaleCondition2 (by positivity)
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * (ArithmeticCore.Scales.tOfScale s)) := by gcongr
    _ ≤ s.J := by linarith
theorem _root_.ArithmeticCore.Scales.eventually_budget_ratio_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k,
    ((s.floorJPower C₀ + 1 : ℕ) * (s.budget n C₀ k : ℝ)) / s.budget n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s ⟨_, _, hb⟩ hIndexJ k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hIndexJ
  have base : (1 : ℝ) ≤ s.baseSizeBound n C₀ := (one_le_pow₀ hIndexJ).trans (Nat.le_ceil _)
  have house_pow_le2 : (1 : ℝ) ≤ (s.baseSizeBound n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.floorJPower C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.floorJPower C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have hJPowersBound : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.baseSizeBound n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.budget, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.baseSizeBound n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.baseSizeBound n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.baseSizeBound n C₀ : ℝ) ^ k * s.baseSizeBound n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
theorem _root_.ArithmeticCore.Scales.eventually_exception_rate_bounds : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, (s.exceptionRateNNReal 16 : ℝ) = s.invLambdaPow 16 ∧ s.invLambdaPow 16 * s.lam ^ 4 ≤ 1 ∧ s.invLambdaPow 16 ≤ 1 ∧ s.invLambdaPow 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.invLambdaPow 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.invLambdaPow 16 ≤ 1 / 2 := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 80 60 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_lambda_power_absorption 324 4 11 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_lambda_power_absorption 2 0 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hl hIndexJ h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hJPos : 0 < s.J := lt_of_lt_of_le (by positivity) hIndexJ
  have hInvLambdaPowPos : ∀ c, 0 < s.invLambdaPow c := fun c => by unfold Sc.invLambdaPow; positivity
  have ti₁ : ∀ c, s.invLambdaPow c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.invLambdaPow 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hInvLambdaPowPos 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.invLambdaPow, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hInvLambdaPowPos 16).le]
theorem _root_.ArithmeticCore.Scales.eventually_sqrt_error_le_scaled_bound (a : ℕ)
    (hAlBound2 : 2 * a + 3 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, 3 + 20 * √(2 * (ArithmeticCore.Scales.tOfScale s) ^ 2 * s.lam + 1) ≤ (ArithmeticCore.Scales.invLogPow s) a * s.lam := by
  filter_upwards [ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (43 ^ 2) (2 * (a + 1)) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s h ⟨ht, hl, _⟩
  clear hAlBound2
  have root : 43 * (ArithmeticCore.Scales.tOfScale s) ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ (ArithmeticCore.Scales.tOfScale s) * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : ((ArithmeticCore.Scales.tOfScale s) * √s.lam) ^ 2 = (ArithmeticCore.Scales.tOfScale s) ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * (ArithmeticCore.Scales.tOfScale s) ^ 2 * s.lam + 1) ≤ 2 * ((ArithmeticCore.Scales.tOfScale s) * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [ArithmeticCore.Scales.invLogPow, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ (ArithmeticCore.Scales.tOfScale s) ^ a * (43 * ((ArithmeticCore.Scales.tOfScale s) * √s.lam)) := by gcongr; linarith
    _ = 43 * (ArithmeticCore.Scales.tOfScale s) ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end AuxiliaryTheory.PrimeCoordinates.EventMeasure
