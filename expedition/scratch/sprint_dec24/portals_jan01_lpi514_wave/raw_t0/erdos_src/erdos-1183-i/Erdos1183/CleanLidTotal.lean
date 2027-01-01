import Erdos1183.CleanDensity
import Mathlib.Algebra.BigOperators.Intervals

/-!
A finite bound on the total nominal cost of every later
supermask, valid uniformly in the terminal epoch.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

def remaining (u : ℕ) : ℝ := 2/2^(u/2)+2/2^((u+1)/2)

theorem remaining_nn (u : ℕ) : 0 ≤ remaining u := by
  unfold remaining
  positivity

theorem remaining_step (u : ℕ) : Zrate u ≤ -remaining (u+1) - -remaining u := by
  have hh : Zrate u ≤ 1/2^(u/2) := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega : u/2 ≤ 4*u/5))
  refine hh.trans_eq ?_
  rw [remaining,remaining,show (u+1+1)/2=u/2+1 by omega,pow_succ 2 (u/2)]
  ring

theorem remaining_le (u : ℕ) : remaining u ≤ 4/2^(u/2) := by
  have hh : (2:ℝ)/2^((u+1)/2) ≤ 2/2^(u/2) := div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold remaining
  exact (add_le_add le_rfl hh).trans_eq (by ring)

theorem Zrate_total (n m : ℕ) : ∑ j ∈ Ico n m, Zrate j ≤ 4/2^(n/2) := by
  rcases le_total n m with h|h
  · refine (sum_le_sum (s := Ico n m) (fun j _ => remaining_step j)).trans ?_
    rw [sum_Ico_sub (fun j => -remaining j) h]
    linarith only [remaining_nn m,remaining_le n]
  rw [Ico_eq_empty_of_le h,sum_empty]
  positivity

end
end Erdos1183.Near.Schedule
