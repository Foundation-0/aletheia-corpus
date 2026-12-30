import Init

-- test the mod proof
example (b m : Nat) (hb : b < 2) : (b + 2 * m) % 2 = b := by
  rw [Nat.add_mod]
  have h2m : (2 * m) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h2 : 2 % 2 = 0 := by decide
    rw [h2]
    simp
  rw [h2m, Nat.add_zero]
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))]
  rw [Nat.mod_eq_of_lt hb]

-- test the div proof
example (b m : Nat) (hb : b < 2) : (b + 2 * m) / 2 = m := by
  have hmod : (b + 2 * m) % 2 = b := by
    rw [Nat.add_mod]
    have h2m : (2 * m) % 2 = 0 := by
      rw [Nat.mul_mod]
      have h2 : 2 % 2 = 0 := by decide
      rw [h2]
      simp
    rw [h2m, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2))]
    rw [Nat.mod_eq_of_lt hb]
  have hdivmod := Nat.div_add_mod (b + 2 * m) 2
  -- hdivmod : 2 * ((b + 2*m) / 2) + (b + 2*m) % 2 = b + 2*m
  rw [hmod] at hdivmod
  -- hdivmod : 2 * ((b + 2*m) / 2) + b = b + 2*m
  have hcancel : 2 * ((b + 2 * m) / 2) = 2 * m := by
    apply Nat.add_right_cancel (m := b)
    -- goal: 2 * ((b + 2*m) / 2) + b = 2*m + b
    rw [Nat.add_comm (2*m) b]
    exact hdivmod
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hcancel
