import Erdos1183.CleanRowLimits
import Erdos1183.CleanFreshFee

/-! At the early seed height the logarithmic grid already
contains enough columns to absorb the final-mask price. -/

namespace Erdos1183.Terminal.Run
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree.Compare.Clock Recipe.Tuning
open scoped Classical
noncomputable section

variable {D R n i j C a b c K s J t τ : ℕ}

theorem quota_covers (s K : ℕ) : K*s ≤ 1024*gridQuota s K := by
  unfold gridQuota
  exact (Nat.mul_le_mul_right _ (Nat.le_succ K)).trans (Nat.lt_mul_div_succ _ (by decide : 0 < 1024)).le

theorem early_gain (hc : 8*2^J*c ≤ budget J*J^8*s) :
    Real.exp (-(finalRate (budget J) J/8) * s) * 2^c ≤ 1 := by
  have hx : 8*(2:ℝ)^J*c ≤ (budget J:ℝ) * (J:ℝ)^8*s := by exact_mod_cast hc
  have ht : (c:ℝ) ≤ finalRate (budget J) J/8 * s := by
    unfold finalRate
    field_simp
    linarith only [hx]
  refine (mul_le_mul_of_nonneg_left (pow_two_exp c) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff,neg_mul]
  linarith only [ht]

theorem early_cover (hm : lg n+1 ≤ 2*(R*128)*s) (hu : 2^J ≤ K)
    (hj : 8*(D+256)*(2*(R*128))*1024 ≤ J) :
    8*2^J*rowExponent D n ≤ budget J*J^8*gridQuota s K := by
  have hb : 0 < budget J :=
    lt_of_lt_of_le (Nat.pow_pos (by decide)) (mass_size (base J)).1
  have hy : J ≤ budget J*J^8 :=
    (Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans (Nat.le_mul_of_pos_left _ hb)
  calc
    _ = 8*(D+256)*(2^J*(lg n+1)) := by unfold rowExponent; ring
    _ ≤ 8*(D+256)*(K*(2*(R*128)*s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hm)
    _ = 8*(D+256)*(2*(R*128))*(K*s) := by ring
    _ ≤ 8*(D+256)*(2*(R*128))*(1024*gridQuota s K) :=
      Nat.mul_le_mul_left _ (quota_covers s K)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (hj.trans hy)

theorem row_seed (τ D R : ℕ) (hr : 0 < R) : ∀ᶠ n in atTop,
    Real.exp (-(finalRate (budget (seedEpoch τ (idx n))) (seedEpoch τ (idx n))/8) *
      gridQuota (lg n/R/128) (uAt n)) * 2^(rowExponent D n) ≤ 1 := by
  filter_upwards [rounded (Nat.mul_pos hr (by decide : 0 < 128)),seed_clock τ,
    (seed_rises τ).eventually (eventually_ge_atTop (8*(D+256)*(2*(R*128))*1024))]
    with n hm hτ hj
  rw [← Nat.div_div_eq_div_mul] at hm
  apply early_gain
  refine early_cover hm ?_ hj
  exact Nat.pow_le_pow_right (by decide) ((epoch_le hτ).trans (Nat.div_le_self _ 2))

end
end Erdos1183.Terminal.Run
