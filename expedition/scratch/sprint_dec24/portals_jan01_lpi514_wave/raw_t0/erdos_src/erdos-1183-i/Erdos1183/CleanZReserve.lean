import Erdos1183.CleanZGrid
import Erdos1183.CleanFreshShort

/-!
Retain the entire ordinary opening price and a reserve large
enough for all incident remote slabs in the second conditioning.
-/
namespace Erdos1183.Near.Opening
open Finset Schedule
open scoped Classical
noncomputable section

def reserve (J : ℕ) := 2^(J/8)
def threshold (J : ℕ) := Real.exp (-(reserve J:ℝ))
def gain (J : ℕ) := 4*(reserve J:ℝ)

namespace Gate
variable {Ω W M ι : Type*} {κ : ι → Type*} {J : ℕ}
    (a : Gate Ω W M ι κ J)

theorem ample (hJ : 256 ≤ J) :
    gain J + coarseLoss a.R a.height ≤ mean J a.height a.size a.R 0 / 2000 := by
  have hs := a.scale
  have hh : (2:ℝ)^15 * 2^(J/8) * 2^(4*J/5) ≤ 2^a.height := by
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := hs.epoch; omega)
  have he : (2:ℝ)^15 * reserve J ≤ 2*mean J a.height a.size a.R 0 := by
    rw [mean,Zrate,reserve,Nat.cast_pow,Nat.cast_ofNat,one_div,
      inv_mul_eq_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hh.trans hs.length_lo
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hs.one (by decide : 2 ≤ 4)) hs.pos.le
  unfold gain coarseLoss originCredit
  linarith only [he,hs.mean_power 0,hd,hs.area]

theorem risk_bound (hJ : 256 ≤ J) :
    a.risk ≤ Real.exp (-gain J) * Real.exp (-coarseLoss a.R a.height) := by
  rw [← Real.exp_add,risk,Real.exp_le_exp,neg_mul]
  have hh := a.ample hJ
  have ht := a.scale.z_large
  rw [mean] at hh ht
  linarith only [hh,ht]

theorem fresh_bound (hJ : 256 ≤ J) :
    a.freshFee ≤ Real.exp (-gain J) *
      ((1/2:ℝ)^a.size * Real.exp (-coarseLoss a.R a.height)) := by
  refine le_trans ?_ (a.scale.z_fee.trans ?_)
  · unfold freshFee loss risk
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [freshPrice,freshPrice]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold hammingFee
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) a.scale.size _) (Real.exp_pos _).le
  rw [shortPrice,mul_left_comm (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith only [a.ample hJ])

end Gate
end
end Erdos1183.Near.Opening
