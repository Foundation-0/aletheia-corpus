def sexa3 (a b c : Nat) : Nat := a * 3600 + b * 60 + c

theorem sexa3_expand (a b c : Nat) : sexa3 a b c = 3600 * a + 60 * b + c := by
  unfold sexa3
  rw [Nat.mul_comm a 3600, Nat.mul_comm b 60]

theorem battani_solar_epicycle_radius :
    sexa3 2 4 0 + 60 / 2 + 60 / 4 = sexa3 2 4 45 ∧
    sexa3 2 4 45 = 7485 ∧
    sexa3 2 4 45 * 14400 = 499 * sexa3 60 0 0 ∧
    sexa3 2 4 45 < sexa3 2 30 0 := by
  decide

