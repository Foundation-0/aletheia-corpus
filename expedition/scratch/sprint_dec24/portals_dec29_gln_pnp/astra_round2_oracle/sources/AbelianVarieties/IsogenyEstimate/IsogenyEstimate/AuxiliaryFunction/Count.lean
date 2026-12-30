import Mathlib
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

open IsogenyEstimate.TranscendenceArgument

theorem rho_mul_vanishingOrder_div_variableL (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    A.rho ℓ * VanishingOrderParameter ℓ / A.StripHeight ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.StripHeight, VanishingOrderParameter, DegreeParameter]
  push_cast
  field_simp
  ring

theorem two_mul_rho_mul_vanishingOrder_div_variableL (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    2 * A.rho ℓ * VanishingOrderParameter ℓ / A.StripHeight ℓ = 4 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.StripHeight, VanishingOrderParameter, DegreeParameter]
  push_cast
  field_simp
  ring

theorem three_mul_rho_mul_vanishingOrder_div_variableL (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    3 * A.rho ℓ * VanishingOrderParameter ℓ / A.StripHeight ℓ = 6 * 10 ^ 5 * (ℓ : ℝ) ^ 23 := by
  have h0 : (ℓ : ℝ) ≠ 0 := by positivity
  simp only [A.rho, A.StripHeight, VanishingOrderParameter, DegreeParameter]
  push_cast
  field_simp
  ring

theorem rho_mul_vanishingOrderParameter_eq (ℓ : ℕ) : A.rho ℓ * VanishingOrderParameter ℓ = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := by
  simp only [A.rho, VanishingOrderParameter, DegreeParameter]
  push_cast
  ring

end IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

namespace IsogenyEstimate.TranscendenceArgument

open IsogenyEstimate.TranscendenceArgument.AuxiliaryPolyPigeonhole

theorem auxiliaryFunction_count : IsogenyEstimate.TranscendenceArgument.A.A4n := by
  intro ℓ hℓ
  have h1 : 1 ≤ ℓ := by omega
  refine ⟨2 * (2 * 10 ^ 5 * ℓ ^ 23) + 1, ⟨2 * 10 ^ 5 * ℓ ^ 23, rfl⟩, ?_, ?_⟩
  · rw [two_mul_rho_mul_vanishingOrder_div_variableL ℓ h1]
    push_cast
    linarith
  · rw [three_mul_rho_mul_vanishingOrder_div_variableL ℓ h1]
    push_cast
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 23 := one_le_pow₀ (by exact_mod_cast h1)
    nlinarith

theorem A4count_holds : IsogenyEstimate.TranscendenceArgument.A.A4count := by
  intro ℓ n1 hℓ hn1
  have h1 : 1 ≤ ℓ := by omega
  have hL : (46000 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hL0 : (0 : ℝ) < (ℓ : ℝ) := by linarith
  rw [three_mul_rho_mul_vanishingOrder_div_variableL ℓ h1] at hn1
  set q : ℝ := A.rho ℓ * VanishingOrderParameter ℓ with hq
  have hqe : q = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 30 := rho_mul_vanishingOrderParameter_eq ℓ
  have hq1 : 6 ≤ q := by
    rw [hqe]
    have : (1 : ℝ) ≤ (ℓ : ℝ) ^ 30 := one_le_pow₀ (by linarith)
    nlinarith
  have hbase : 4 * A.M1 ℓ / A.eps ℓ = Real.exp (Real.log 4 + 7 / 2 * q) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), A.M1, A.eps, mul_div_assoc, ← Real.exp_sub]
    congr 2
    rw [hq]
    ring
  rw [hbase, ← Real.exp_nat_mul]
  have h2 : (2 : ℝ) ^ (VanishingOrderParameter ℓ * DegreeParameter ℓ ^ 4) = Real.exp ((VanishingOrderParameter ℓ * DegreeParameter ℓ ^ 4 : ℕ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2, Real.exp_lt_exp]
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hT : ((VanishingOrderParameter ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
    simp only [VanishingOrderParameter, DegreeParameter]
    push_cast
    ring
  have hD : ((DegreeParameter ℓ : ℕ) : ℝ) ^ 4 = (ℓ : ℝ) ^ 56 := by
    simp only [DegreeParameter]
    push_cast
    ring
  push_cast
  rw [hT, hD]
  have hn0 : (0 : ℝ) ≤ n1 := Nat.cast_nonneg n1
  have hA : Real.log 4 + 7 / 2 * q ≤ 4 * q := by linarith
  have hA0 : 0 ≤ Real.log 4 + 7 / 2 * q := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  set L := (ℓ : ℝ) with hLdef
  have hL28 : 0 < L ^ 28 := by positivity
  have hL53 : 0 < L ^ 53 := by positivity
  have hL3 : (46000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have key : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q) ≤
      (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) := by
    have hn1' : (n1 : ℝ) ≤ 6 * 10 ^ 5 * L ^ 23 := by linarith
    have e1 : (4 * (2 * 10 ^ 5 * L ^ 28) * n1) ≤ (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) :=
      mul_le_mul_of_nonneg_left hn1' (by positivity)
    rw [← hqe]
    calc (4 * (2 * 10 ^ 5 * L ^ 28) * n1) * (Real.log 4 + 7 / 2 * q)
        ≤ ((4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23)) * (Real.log 4 + 7 / 2 * q) :=
          mul_le_mul_of_nonneg_right e1 hA0
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (by positivity)
  refine lt_of_le_of_lt key ?_
  have e2 : (4 * (2 * 10 ^ 5 * L ^ 28)) * (6 * 10 ^ 5 * L ^ 23) * (4 * (2 * 10 ^ 5 * L ^ 30)) =
      (2 * 10 ^ 5 * L ^ 28) * (192 * 10 ^ 10 * L ^ 53) := by ring
  have e3 : 2 * 10 ^ 5 * L ^ 28 * L ^ 56 * Real.log 2 =
      (2 * 10 ^ 5 * L ^ 28) * (L ^ 53 * L ^ 3 * Real.log 2) := by ring
  rw [e2, e3]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : L ^ 53 * (46000 : ℝ) ^ 3 * 0.6931471803 ≤ L ^ 53 * L ^ 3 * Real.log 2 := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hL3 hL53.le) hlog2.le (by norm_num) (by positivity)
  nlinarith

end IsogenyEstimate.TranscendenceArgument
