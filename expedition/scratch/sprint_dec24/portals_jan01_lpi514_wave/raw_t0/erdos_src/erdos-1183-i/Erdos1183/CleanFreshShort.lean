import Erdos1183.CleanFreshFee
import Erdos1183.CleanCumulative
import Erdos1183.CleanZFresh

/-!
Quantitative reduction of both sorts of shortage. The resulting
term retains the full fair-sign price plus independent savings
on the scale of the nominal coverage at the actual mask.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {J i s m c j : ℕ} {R : ℝ}

def cumulativeMean (M : ℝ) := 9*M/1000

def shortPrice (s : ℕ) (M : ℝ) := (1/2:ℝ)^s * Real.exp (-M/2000)

namespace Scale
variable (v : Scale J i s R)

include v

theorem fresh_mean (hc : quota J i s R 0 ≤ c) {d : ℕ} (hd : d ≤ 2) (j : ℕ) :
    cumulativeMean (mean J i s R (j+1)) ≤ ((c-d:ℕ):ℝ) * (density R i j / Zrate J) := by
  have hm : 0 ≤ density R i j := le_trans (by have := v.pos; unfold finalRate; positivity) (final_le v.large.sixteen v.pos.le j)
  have hh := zcut_keep v.z_large hc hd
  have hz := Zrate_pos J
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (div_nonneg hm hz.le))
  rw [mean,mean,cumulativeMean]
  exact le_of_eq (by field_simp)

theorem fresh_quota (hj : j < group i) :
    (quota J i s R (j+1):ℝ) ≤ mean J i s R (j+1)/50000 :=
  cutoff_upper v.large.1 (hj.trans_le (group_le v.large.1))
    (by linarith only [v.mean_large (j+1),v.one])

theorem fresh_drop (hj : j < group i) :
    (quota J i s R (j+1):ℝ) ≤ (1-3/4)*cumulativeMean (mean J i s R (j+1)) := by
  unfold cumulativeMean
  linarith only [v.fresh_quota hj,v.mean_large (j+1),v.one]

theorem cumulative_fee (hj : j < group i) :
    freshPrice (sizeBound i) s (excess R i) 2 * 2^(quota J i s R (j+1)) *
        Real.exp (-((3/4:ℝ)^2)*cumulativeMean (mean J i s R (j+1))/4) ≤
      shortPrice s (mean J i s R (j+1)) := by
  refine (mul_le_mul_of_nonneg_right (fresh_bound _ _ _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,shortPrice]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,cumulativeMean]
  linarith only [v.fresh_quota hj,v.excess_fee (j+1),v.mean_large (j+1),v.one]

theorem z_fee :
    freshPrice (sizeBound i) s (excess R i) 2 * Real.exp (-Zrate J*s/32) ≤
      shortPrice s (mean J i s R 0) := by
  have hh := fresh_bound i s (excess R i) 0
  rw [pow_zero,mul_one,Nat.cast_zero,add_zero] at hh
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,← Real.exp_add,shortPrice,neg_mul,show Zrate J*s = mean J i s R 0 by rfl]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  linarith only [v.excess_fee 0,v.z_large]

theorem short_origin (j : ℕ) :
    shortPrice s (mean J i s R j) ≤ (1/2:ℝ)^s * Real.exp (-(originCredit R i)/32) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp,originCredit]
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ v.one (by decide : 2 ≤ 4)) v.pos.le
  linarith only [v.mean_power j,v.area,hh]

end Scale
end
end Erdos1183.Near.Schedule
