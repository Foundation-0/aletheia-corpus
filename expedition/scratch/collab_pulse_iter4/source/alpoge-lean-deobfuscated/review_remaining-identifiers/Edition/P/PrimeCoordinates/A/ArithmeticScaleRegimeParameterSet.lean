/- Reading edition
Restates the scale parameter set constraints in an arithmetic scale regime with an encoded
auxiliary quantity. It shows the constraints hold eventually under side conditions and
derives logarithmic and power bounds from them.
-/

import P.PrimeCoordinates.S.StabilizerProjectionErrorBounds
import P.Arithmetic.S.ScaleFilterAndPowerEstimates
import P.PrimeCoordinates.F.ForwardBoundsForIncreasingBudgets
import P.PrimeCoordinates.T.TowerScaleAndBudgetBounds

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scale3.logT]
open MetricCone
structure _root_.ArithmeticCore.Scale3.ParameterSet (s : Sc) (n C₀ p : ℕ) : Prop where
  powerBound3 : 10 ≤ s.J
  t_lower_bound : 2 ≤ (ArithmeticCore.Scale3.tOfScale s)
  scaled_linear_term_le_fourth_pow : (n : ℝ) + 1 ≤ (ArithmeticCore.Scale3.tOfScale s)
  logEventually : (ArithmeticCore.Scale3.tOfScale s) ≤ s.lam
  sq_le : (ArithmeticCore.Scale3.tOfScale s) ^ 2 ≤ s.J
  hEntropyErrorLe : 16 * s.lam ^ 2 * entropyError s ≤ 1
  hLogBound8 : ∀ k ≤ 2 * n + 51, Real.log (s.budget n C₀ k) ≤ s.J
  hLogLeSq : Real.log (p ^ n : ℕ) ≤ (ArithmeticCore.Scale3.tOfScale s) ^ 2
  ratio : ∀ k, 2 * (s.budget n C₀ k : ℝ) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  budgetGrowth : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  hOneLeP : 1 ≤ p
theorem _root_.ArithmeticCore.Scale3.eventually_scaled_bound_le_exception (c : ℕ)
    (hBeLe2 : 4 * c + 1 ≤ ArithmeticCore.Scale3.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, s.lam ^ c * entropyError s ≤
        s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scale3.eventually_entropy_error_le c (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_le_J 0 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))] with s h h0
  clear hBeLe2
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.ArithmeticCore.Scale3.eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scale3.Control (n : ℝ)] [ArithmeticCore.Scale3.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scale3.scaleFilter, ∀ p :
        PrimeInDyadicInterval C₀ s.J, ArithmeticCore.Scale3.ParameterSet s n C₀ p.1 := by
  filter_upwards [ArithmeticCore.Scale3.eventually_le_J 10 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_scale_pos,
    ArithmeticCore.Scale3.eventually_le_log (n + 1) (ArithmeticCore.Scale3.nat_succ_le_T n),
    ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_scaled_bound_le_exception 3 (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_le_lambda 16 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scale3.eventually_size_and_log_bounds n (by omega : 1 ≤ C₀),
    ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (ArithmeticCore.Scale3.prod_bound_le_T n C₀)
        (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scale3.eventually_le_log ((n + 4) * C₀ + 21) (ArithmeticCore.Scale3.n_add_four_mul_add_le_T n C₀)]
    with s hIndexJ ⟨ht, hLe3, hLamPowLeJ⟩ hn hsq hκ hKappa11 ⟨_, hSecond8, hbase⟩ hLogBound28 hc p
  set b : ℝ := (s.baseSizeBound n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hTenMulJFifthLeTwentieth : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hTenMulJFifthLeTwentieth.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hBudgetCastEq : ∀ k, (s.budget n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.budget, hb]
  have hOneLeBPow : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hIndexJ, ht, hn, hLe3, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.invLambdaPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * entropyError s ≤ s.lam * s.lam ^ 2 * entropyError s := by gcongr; exact entropyError_nonneg s
      _ = s.lam ^ 3 * entropyError s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.budget n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hBudgetCastEq]; positivity) (by rw [hBudgetCastEq, pow_succ]; nlinarith [hOneLeBPow k])
      _ = (k + 1) * s.logSizeBound n C₀ := by rw [Real.log_pow, Sc.logSizeBound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (ArithmeticCore.Scale3.tOfScale s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) :=
            pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSizeBound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (ArithmeticCore.Scale3.tOfScale s) ^ 2 := by nlinarith
  · rw [hBudgetCastEq, hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hOneLeBPow k))]
  · rw [hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k]
namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ArithmeticCore.Scale3.ParameterSet s n C₀ p)
include h
theorem _root_.ArithmeticCore.Scale3.ParameterSet.two_le_J : 2 ≤ s.J := by linarith [h.powerBound3]
theorem _root_.ArithmeticCore.Scale3.ParameterSet.log_card_prime_power_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤
    s.J := by
  rw [ZMod.card]
  exact h.hLogLeSq.trans h.sq_le
theorem _root_.ArithmeticCore.Scale3.ParameterSet.exists_rounded_average (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤
    s.J⁻¹ ^ a := by
  have hIndexJ : 0 < s.J := by linarith [h.powerBound3]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity)
      (by rw [← div_eq_mul_inv, div_le_one hIndexJ]; exact h.powerBound3)
end ParameterSet
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
