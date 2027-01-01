import Erdos1183.CleanEpochLater
import Erdos1183.CleanLatePrice

/-!
A uniform minimal saving, a separate promotion saving through the
whole live window, and a much larger saving for original-stage or
originally unexposed repetitions.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {J i t d s : ℕ} {R : ℝ}

def fineLoss (R : ℝ) (i : ℕ) := R / (i:ℝ)^6
def extraLoss (R : ℝ) (i : ℕ) := promotionCredit R (2*i) / 32
def coarseLoss (R : ℝ) (i : ℕ) := originCredit R i / 32

namespace Scale
variable (v : Scale J i s R)
include v

theorem huge : (524288:ℝ) ≤ i := by
  have hd : 257 ≤ digits i := Nat.succ_le_succ v.large.2
  have he := v.large.bits_small
  exact_mod_cast (show 524288 ≤ i by omega)

theorem fine_le : fineLoss R i ≤ R/((524288:ℝ)*i^5) := by
  have hi := v.one
  unfold fineLoss
  apply div_le_div_of_nonneg_left v.pos.le (by positivity)
  rw [show (6:ℕ) = 5+1 from rfl,pow_succ' (i:ℝ) 5]
  exact mul_le_mul_of_nonneg_right v.huge (by positivity)

theorem fine_now (hd : d ≤ i^2) : Epoch.laterPrice R i d ≤ Real.exp (-fineLoss R i) := by
  have hi := v.one
  have h₁ : (((d+1:ℕ):ℝ)+1) ≤ 2*i^2 := by
    have hd' : (d:ℝ) ≤ (i:ℝ)^2 := by exact_mod_cast hd
    push_cast
    linarith only [hd',v.high,pow_le_pow_right₀ hi (by decide : 1 ≤ 2)]
  have h₂ := (div_le_iff₀ (by positivity : (0:ℝ) < 4096*i)).mp v.retained_margin
  rw [Epoch.laterPrice,Real.exp_le_exp,neg_div,neg_le_neg_iff]
  refine v.fine_le.trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_left (Nat.cast_nonneg (quotaErrors R i))
    (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ 2) (by norm_num : (0:ℝ) ≤ 64)))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ (i:ℝ)^4)]

theorem fine_extra : fineLoss R i ≤ extraLoss R i := by
  have hi := v.one
  have hu : (root4 (2*i):ℝ)^2 ≤ 2*i := by
    exact_mod_cast root4_sq (by have := v.large.sixteen; omega : 16 ≤ 2*i)
  refine v.fine_le.trans ?_
  rw [extraLoss,promotionCredit,div_div]
  apply div_le_div_of_nonneg_left v.pos.le (by have := root4_pos (2*i); positivity)
  have he : (i:ℝ) ≤ (i:ℝ)^5 := by simpa using pow_le_pow_right₀ hi (by decide : 1 ≤ 5)
  linarith only [hu,he,hi]

theorem extra_now (ht : t ≤ 2*i) :
    Real.exp (-(promotionCredit R t)/32) ≤ Real.exp (-extraLoss R i) := by
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff,extraLoss]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold promotionCredit
  apply div_le_div_of_nonneg_left v.pos.le (by have := root4_pos t; positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (root4_mono ht)) 2) (by norm_num)

theorem fine_coarse : fineLoss R i ≤ coarseLoss R i := by
  refine v.fine_le.trans ?_
  have hi := v.one
  have h₁ := mul_le_mul_of_nonneg_left (one_le_pow₀ hi (n := 2)) v.pos.le
  have h₂ : R / ((524288:ℝ)*i^5) ≤ R/524288 :=
    div_le_div_of_nonneg_left v.pos.le (by norm_num)
      (by linarith only [one_le_pow₀ hi (n := 5)])
  unfold coarseLoss originCredit
  linarith only [h₁,h₂,v.pos]

end Scale
end
end Erdos1183.Near.Schedule
