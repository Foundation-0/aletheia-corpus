import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Elementary bit scales. All growth estimates refer to one eventually
large integer, so later estimates can be conjoined with filter_upwards. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}


theorem pow_small (c k : ℕ) : ∀ᶠ n : ℕ in atTop, c * (n+1)^k ≤ 2^n := by
  have he := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k
    (by norm_num : (1:ℝ) < 2)).bound
    (show (0:ℝ) < 1/((c+1:ℕ)*2^k:ℕ) by positivity)
  filter_upwards [he,eventually_ge_atTop 1] with n h hn
  have hc : (0:ℝ) < ((c+1:ℕ)*2^k:ℕ) := by positivity
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    one_div,← div_eq_inv_mul,le_div_iff₀ hc] at h
  have hm : n^k*((c+1)*2^k) ≤ 2^n := by exact_mod_cast h
  calc
    _ ≤ (c+1)*(2*n)^k := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (by omega) _)
    _ = n^k*((c+1)*2^k) := by rw [mul_pow]; ring
    _ ≤ _ := hm

def lg (n : ℕ) := Nat.log 2 n
def quart (n : ℕ) := Nat.sqrt (Nat.sqrt n)
def order (n : ℕ) := quart (lg n)

theorem lg_mono : Monotone lg := fun _ _ h => Nat.log_mono_right h
theorem lg_lo (hn : 0 < n) : 2^lg n ≤ n := Nat.pow_log_le_self 2 hn.ne'
theorem lg_hi (n : ℕ) : n < 2^(lg n+1) := Nat.lt_pow_succ_log_self (by decide) _
theorem lg_le (hn : n < 2^(k+1)) : lg n ≤ k := by
  by_cases h : 0 < n
  · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow h.ne' hn)
  simp [lg,show n = 0 by omega]
theorem le_lg (hn : 2^k ≤ n) : k ≤ lg n := Nat.le_log_of_pow_le (by decide) hn

theorem lg_large : Tendsto lg atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (2^k)] with n h
  exact le_lg h

theorem root : k ≤ quart n ↔ k^4 ≤ n := by
  rw [quart,Nat.le_sqrt',Nat.le_sqrt',← pow_mul]

theorem quart_lt : quart n < k ↔ n < k^4 := by rw [← not_le,root,not_le]

theorem quart_lo (n : ℕ) : quart n ^ 4 ≤ n := root.mp le_rfl
theorem quart_hi (n : ℕ) : n < (quart n+1)^4 := quart_lt.mp (Nat.lt_succ_self _)

theorem quart_mono : Monotone quart := fun i _ h => root.mpr ((quart_lo i).trans h)
theorem quart_large : Tendsto quart atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (k^4)] with n h
  exact root.mpr h

theorem order_large : Tendsto order atTop atTop := quart_large.comp lg_large
theorem order_mono : Monotone order := quart_mono.comp lg_mono

end
end Erdos1183.Growth
