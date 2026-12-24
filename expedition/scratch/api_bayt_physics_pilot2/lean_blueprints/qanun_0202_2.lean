theorem dip_radius_relation (R h p q : Nat) (hcos : R * q = (R + h) * p) :
    R * q = R * p + h * p := by
  rw [hcos, Nat.add_mul]

theorem dip_instance : 3 * 4 = (3 + 1) * 3 ∧ 3 * 4 = 3 * 3 + 1 * 3 := by
  decide
