/-- Days in y Egyptian years of 365 days plus d days. -/
def egyptianDays (y d : Nat) : Nat := 365 * y + d

theorem egyptianDays_succ (y d : Nat) :
    egyptianDays (y + 1) d = egyptianDays y d + 365 := by
  unfold egyptianDays
  omega

theorem iqtisas_mean_motion_brackets :
    egyptianDays 19 300 = 7235 ∧ egyptianDays 26 99 = 9589 ∧ egyptianDays 144 37 = 52597 ∧
    885 * 490 ≤ egyptianDays 19 300 * 60 ∧ egyptianDays 19 300 * 60 < 886 * 490 ∧
    1653 * 348 ≤ egyptianDays 26 99 * 60 ∧ egyptianDays 26 99 * 60 < 1654 * 348 ∧
    21915 * 144 ≤ egyptianDays 144 37 * 60 ∧ egyptianDays 144 37 * 60 < 21916 * 144 := by
  decide

