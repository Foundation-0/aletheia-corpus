def sumSquares : Nat -> Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares, Nat.mul_add, ih]
    rw [Nat.mul_comm n (n + 1), Nat.mul_assoc, Nat.mul_left_comm 6 (n + 1),
        <- Nat.mul_add, Nat.mul_assoc (n + 1)]
    apply congrArg (Nat.mul (n + 1))
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
