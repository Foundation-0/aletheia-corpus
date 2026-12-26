def egyptianDays (y d : Nat) : Nat := y * 365 + d

theorem egyptianDays_add (y d : Nat) : egyptianDays (y + 1) d = egyptianDays y d + 365 := by
  unfold egyptianDays
  omega

theorem iqtisas_jupiter_period :
    egyptianDays 213 240 = 77985 ∧
    egyptianDays 213 240 * 2 = 18 * 8665 ∧
    egyptianDays 213 240 = 18 * 4332 + 9 := by decide

