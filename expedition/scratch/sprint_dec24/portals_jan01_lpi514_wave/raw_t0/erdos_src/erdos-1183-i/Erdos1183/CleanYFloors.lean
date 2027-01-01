import Erdos1183.CleanYReach

/-! Both genuine error margins dominate the common first-stage floor. -/
namespace Erdos1183.Near.Remote
open Finset Growth Growth.Design Schedule
open scoped Classical
noncomputable section

variable {J i s : ℕ} {b : ℝ}

theorem witness_floor (hi : 0 < i) :
    (budget i:ℝ) ≤ 1048576*i*witnessBudget i := by
  have h : budget i ≤ 8192*i*stretch i := by
    refine (budget_upper hi).trans (le_trans ?_ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (lg_lo hi))))
    rw [stretch,show (8192:ℕ) = 2^13 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog; omega)
  have hh : (budget i:ℝ) ≤ 8192*i*stretch i := by exact_mod_cast h
  rw [witnessBudget]
  linarith only [hh]

theorem cap_floor (a : Scale J i s (budget i))
    (h : (quotaErrors (budget i) i:ℝ) ≤ 512*b) :
    (budget i:ℝ) ≤ 1048576*i*b := by
  have hi : (0:ℝ) < i := by exact_mod_cast a.large.1
  have hl := (div_le_iff₀ (by positivity : (0:ℝ)<4096*i)).mp a.retained_margin
  linarith only [hl,mul_le_mul_of_nonneg_left h hi.le]

end
end Erdos1183.Near.Remote
