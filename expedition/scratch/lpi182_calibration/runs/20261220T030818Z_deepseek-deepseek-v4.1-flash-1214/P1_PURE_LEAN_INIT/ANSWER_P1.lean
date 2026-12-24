def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem helper (n : Nat) : n * (2 * n + 1) + 6 * (n + 1) = (n + 1 + 1) * (2 * (n + 1) + 1) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul,
    Nat.mul_comm, Nat.add_assoc, Nat.add_comm]
  omega

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares]
    rw [Nat.mul_add]
    rw [ih]
    calc
      n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1))
          = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by ac_rfl
      _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by rw [← Nat.mul_add]
      _ = (n + 1) * ((n + 1 + 1) * (2 * (n + 1) + 1)) := by rw [helper n]
      _ = (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) := by rw [Nat.mul_assoc]
