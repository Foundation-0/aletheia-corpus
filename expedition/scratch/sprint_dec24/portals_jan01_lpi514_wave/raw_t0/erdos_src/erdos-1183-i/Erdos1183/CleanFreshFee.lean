import Erdos1183.CleanEpochCost
import Erdos1183.CleanFresh

/-!
The rounded Hamming allowances together with the two stale sites
and all possible live erasures fit into a fixed fraction of R.
Shortage branches are priced separately at the larger radius.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {J i s m d j : ℕ} {R : ℝ}

def sizeBound (i : ℕ) : ℝ := 2^(i+2)

theorem sizeBound_one (i : ℕ) : 1 ≤ sizeBound i := one_le_pow₀ (by norm_num)

theorem pow_two_exp (n : ℕ) : (2:ℝ)^n ≤ Real.exp n := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h n

theorem fee_bound (i m : ℕ) :
    hammingFee (sizeBound i) m ≤ Real.exp (((i:ℝ)+2)*m+1) := by
  unfold hammingFee sizeBound
  split
  · exact Real.one_le_exp (by positivity)
  rw [← pow_mul,Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using pow_two_exp ((i+2)*m)

theorem fresh_bound (i s m d : ℕ) :
    freshPrice (sizeBound i) s m 2 * 2^d ≤
      (1/2:ℝ)^s * Real.exp (((i:ℝ)+2)*m+3+d) := by
  rw [freshPrice]
  calc
    _ = (1/2:ℝ)^s * (hammingFee (sizeBound i) m * 2^(2+d)) := by rw [pow_add]; ring
    _ ≤ (1/2:ℝ)^s * (Real.exp (((i:ℝ)+2)*m+1) * Real.exp ((2+d:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (fee_bound i m) (pow_two_exp _) (by positivity) (by positivity))
        (by positivity)
    _ = _ := by rw [← Real.exp_add,Nat.cast_add,Nat.cast_ofNat]; congr 2; ring

namespace Scale

variable (v : Scale J i s R)
include v

theorem size : (s:ℝ) ≤ sizeBound i := by
  rw [sizeBound,pow_add]
  linarith only [v.length_hi]

theorem live_cost : (live i:ℝ)*trigger R i ≤ R / 2048 := by
  have h₀ : live i ≤ early i := by unfold live early; omega
  have h₁ : 256*(live i+1)^2 ≤ root4 i :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h₀) _)).trans v.large.window
  have h₂ : (root4 i:ℝ) ≤ R := by linarith only [root4_pos i,v.root]
  have h₃ : (16:ℝ) ≤ live i := by exact_mod_cast
    (show 16 ≤ live i by unfold live; have := digits_pos i; omega)
  exact (live_bill h₁ h₂).trans
    (div_le_div_of_nonneg_left v.pos.le (by norm_num) (by linarith only [h₃]))

theorem actual_fee (hm : m ≤ quotaErrors R i) (hd : d ≤ live i*trigger R i) :
    freshPrice (sizeBound i) s m 2 * 2^d ≤ (1/2:ℝ)^s * Real.exp (R/256) := by
  refine (fresh_bound _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (by positivity))
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < 1024*i)).mp
    ((Nat.cast_le.mpr hm).trans v.error_max)
  have h₂ := mul_le_mul_of_nonneg_right v.high (Nat.cast_nonneg (α := ℝ) m)
  have h₃ : (d:ℝ) ≤ (live i:ℝ)*trigger R i := by exact_mod_cast hd
  linarith only [h₁,h₂,h₃,v.live_cost,v.mass,v.high,Nat.cast_nonneg (α := ℝ) m]

theorem excess_fee (j : ℕ) :
    ((i:ℝ)+2)*excess R i + 3 ≤ mean J i s R j/5000 := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have hr := v.pos
  have h₁ : (excess R i:ℝ) ≤ 2*(R*i^2) :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ R*i^2)).le.trans
      (by linarith only [v.area])
  have h₂ : (i:ℝ)+2 ≤ 2*i := by linarith only [v.high]
  have h₃ := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  have h₄ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ v.one (by decide : 3 ≤ 4)) hr.le
  have h₅ := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ v.one (by decide : 2 ≤ 4)) hr.le
  linarith only [h₃,h₄,h₅,v.area,v.mean_power j]

end Scale
end
end Erdos1183.Near.Schedule
