import Erdos1183.Bits
import Erdos1183.CleanThresholds

/-! Convert actual bit counts into the real exponential credits used
in the conditional moment estimates. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule


theorem bit_exp {v : ℝ} (h : Bits n k) (hv : (k:ℝ) ≤ v) :
    (n:ℝ) ≤ Real.exp v := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ (2:ℝ)^k := by exact_mod_cast h.le
    _ ≤ (Real.exp 1)^k := pow_le_pow_left₀ (by norm_num) he k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr hv

theorem root_price : ∀ᶠ i in atTop, 1024*root4 (2*i)^2 ≤ 2^(97*lg i/100) := by
  filter_upwards [lg_large.eventually (eventually_ge_atTop 40),
    eventually_ge_atTop 16] with i hl hi
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul]
  have hh := root4_upper (show 16 ≤ 2*i by omega)
  have he : 1024^2*(root4 (2*i))^(2*2) ≤
      2^20*(2^1*2^(lg i+1)) :=
    Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _ (lg_hi i).le))
  rw [← pow_add,← pow_add] at he
  exact he.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem charge_fine (R x : ℝ) (h : 2 ≤ x) (hR : 0 ≤ R) :
    3*(R/x^8) ≤ R/x^6 - R/x^8 := by
  have hx : 0 < x := by linarith
  have hh := mul_le_mul_of_nonneg_left (show 4 ≤ x^2 by nlinarith) hR
  field_simp
  linarith only [hh]

theorem charge_coarse (R x : ℝ) (h : 2048 ≤ x) (hR : 0 ≤ R) :
    8*R*x ≤ R*x^2/4/32 - R/x^8 := by
  have hx : 1 ≤ x := by linarith
  have hh : R/x^8 ≤ R := div_le_self hR (one_le_pow₀ hx)
  have he := mul_le_mul_of_nonneg_left (show 1024*x+128 ≤ x^2 by nlinarith) hR
  linarith only [he,hh]

theorem charge_extra (R x y z : ℝ) (hR : 0 ≤ R) (hy : 0 < y)
    (_hx : 0 < x) (hz : 1024*y^2 ≤ z) (h : z ≤ x^8) :
    7*(R/z) ≤ R/(4*y^2)/32 - R/x^8 := by
  have hp : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hh := div_le_div_of_nonneg_left hR hp h
  have hc := div_le_div_of_nonneg_left hR (by positivity) hz
  rw [show R/(4*y^2)/32 = 8*(R/(1024*y^2)) by ring]
  linarith only [hh,hc]
end
end Erdos1183.Growth
