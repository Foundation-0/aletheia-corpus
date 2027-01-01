import Erdos1183.CleanZReserve
import Erdos1183.CleanLevyLimits

/-!
Pay for each coarse supermask slab and the preceding comparison.
The number of masks at one site is at most J plus a final thinning
coin. Each new row has height at most twice its epoch start.
-/
namespace Erdos1183.Near.Opening
open Finset Filter Schedule Schedule.Levy Erdos1183.Growth Erdos1183.Growth.Time
open scoped Classical
noncomputable section

variable {J i b n : ℕ}

structure Ready (J : ℕ) : Prop where
  high : 256 ≤ J
  ordinary : Good J
  exact : exacted J ≤ J/16
  width : 2^(J/16) + 4 + depth J ≤ reserve J
  scope : 3*J+3 ≤ depth J
  slack : ∀ i, J ≤ i → (((J+1)^6:ℕ):ℝ) + 1 ≤ saving i

theorem ready : ∀ᶠ J in atTop, Ready J := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp Levy.slack
  filter_upwards [eventually_ge_atTop 256,good,lg_large.eventually (eventually_ge_atTop 20),
    rank_weak 32 1,enough 4 1,eventually_ge_atTop k] with J hJ hg hl hr he hk'
  rw [pow_one] at hr he
  have hd : depth J ≤ 2^(J/16) := Nat.pow_le_pow_right (by decide) (by omega : 19*rank J/20 ≤ J/16)
  refine ⟨hJ,hg,?_,?_,by omega,?_⟩
  · apply Nat.le_div_iff_mul_le (by decide) |>.mpr
    rw [exacted,show (16:ℕ) = 2^4 by decide,← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 4*lg J/5+4 ≤ lg J)).trans
      (lg_lo (by omega))
  · have hv := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show J/16+3 ≤ J/8 by omega)
    rw [pow_add] at hv
    unfold reserve
    have := Nat.pow_pos (n := J/16) (by decide : 0 < (2:ℕ))
    omega
  intro i hi
  have hh := hk i (hk'.trans hi) i le_rfl (horizon_ge i)
  have hv : 1 ≤ (depth i:ℝ) := by unfold depth; push_cast; exact one_le_pow₀ (by norm_num)
  have hb : (((J+1)^6:ℕ):ℝ) ≤ (((i+1)^6:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 6)
  unfold net at hh
  linarith only [hb,hv,hh]

namespace Ready
variable (a : Ready J)
include a

theorem funding : Funding (moment J) (gain J) (seed J) (threshold J) (prune J) := by
  refine ⟨⟨reserve J,moment J,le_rfl,?_,le_rfl⟩⟩
  have he : (depth J:ℝ)+1 ≤ reserve J := by exact_mod_cast
    (show depth J+1 ≤ reserve J by have := a.width; have := Nat.zero_le (2^(J/16)); omega)
  unfold seed gain
  have ht : (0:ℝ) ≤ moment J := Nat.cast_nonneg _
  linarith only [mul_le_mul_of_nonneg_left he ht, mul_nonneg ht (Nat.cast_nonneg (reserve J))]

theorem narrow (hn : n ≤ 2^(2^(J/16)+1)) :
    threshold J*n ≤ charge J/8 := by
  have hs := balance (n := 2^(J/16)+1+3) (t := depth J) (Q := reserve J)
    (by have := a.width; have := Nat.zero_le (2^(J/16)); omega)
  rw [pow_add _ _ 3] at hs
  have he : (n:ℝ) ≤ 2^(2^(J/16)+1) := by exact_mod_cast hn
  unfold threshold charge
  linarith only [mul_le_mul_of_nonneg_right he (Real.exp_pos (-(reserve J:ℝ))).le,hs]

theorem brief (hi : i ≤ 2*J) (hn : n ≤ (J+1)*(4*2^i)) :
    charge J*n ≤ 1/2 := by
  have hh := Nat.lt_two_pow_self (n := J)
  have hu : n*2 ≤ 2^(3*J+3) := by
    refine le_trans (Nat.mul_le_mul_right 2 (hn.trans
      (Nat.mul_le_mul (show J+1 ≤ 2^J from hh) (Nat.mul_le_mul_left 4
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi))))) ?_
    rw [show 3*J+3 = J+2*J+3 by omega,pow_add,pow_add]
    exact le_of_eq (by ring)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc]
  have he : (n:ℝ)*2 ≤ 2^(3*J+3) := by exact_mod_cast hu
  rw [charge,Real.exp_neg,inv_mul_eq_div,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact he.trans ((two _).trans (Real.exp_le_exp.mpr (Nat.cast_le.mpr a.scope)))

end Ready
end
end Erdos1183.Near.Opening
