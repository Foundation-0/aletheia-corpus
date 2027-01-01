import Erdos1183.GrowthDesign

/-! Numerical separation of the load, slot dimension, bin resolution
and coarse scalar scales. All exponents are integers. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u v x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

structure Space (h : ℕ) : Prop where
  index : 1 < h
  dim : dimension h ≤ h
  logDim : dimLog h ≤ dimension h
  expand : 128*(h+1) ≤ stretch h
  fine : 128*grain h ≤ stretch h
  bit : reserveLog h ≤ stretch h
  cover : dimension h ≤ reserve h
  capacity : 16*reserve h ≤ grain h*dimension h
  paid : Bits (periodSize h) (reserve h/2)

theorem stretch_large (c d : ℕ) : ∀ᶠ h in atTop, c*(h+1)^d ≤ stretch h := by
  filter_upwards [rank_strong (c+d+20) 1] with h hr
  rw [pow_one] at hr
  refine (Nat.mul_le_mul (Nat.lt_two_pow_self (n := c)).le (Nat.pow_le_pow_left (lg_hi h) d)).trans ?_
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold scaleLog
  have hh : c+d+20 + d*lg h + 20*lg h ≤ rank h := by
    linarith only [hr,Nat.zero_le (c*lg h)]
  rw [mul_comm _ d,mul_add,mul_one]
  omega

theorem fund_large : Tendsto fund atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [eventually_ge_atTop n] with i hi
  exact hi.trans (fund_above i).le

theorem period_paid : ∀ᶠ h in atTop, Bits (periodSize h) (reserve h/2) := by
  filter_upwards [fund_large.eventually period,fund_level,rank_upper,
    order_large.eventually (eventually_ge_atTop 8)] with h hp hf hr ho
  change Bits (periodSize h) (width (fund h)) at hp
  apply hp.mono
  have he : rank (fund h)+2 ≤ 2^(order h+4) := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 8 ≤ order h+3)
    rw [show order h+4=order h+3+1 by omega,pow_succ]
    omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  have hb := budget_upper (Nat.zero_lt_of_lt (fund_above h))
  unfold width
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hb)).trans ?_
  rw [show (8192:ℕ)=2^13 by decide,← pow_add,← pow_add,← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (show _ ≤ reserveLog h by unfold reserveLog;omega)
end Design
end
end Erdos1183.Growth
