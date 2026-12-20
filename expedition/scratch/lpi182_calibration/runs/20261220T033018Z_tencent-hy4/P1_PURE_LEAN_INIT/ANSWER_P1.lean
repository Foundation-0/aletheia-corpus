def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares]
    rw [Nat.mul_add]
    rw [ih]
    have h1 : n * (2 * n) = 2 * (n * n) := by
      calc
        n * (2 * n) = n * (n * 2) := by rw [Nat.mul_comm 2 n]
        _ = (n * n) * 2 := by exact (Nat.mul_assoc n n 2).symm
        _ = 2 * (n * n) := by rw [Nat.mul_comm]
    have h2 : (n * n) * (2 * n) = 2 * ((n * n) * n) := by
      calc
        (n * n) * (2 * n) = (n * n) * (n * 2) := by rw [Nat.mul_comm 2 n]
        _ = ((n * n) * n) * 2 := by exact (Nat.mul_assoc (n * n) n 2).symm
        _ = 2 * ((n * n) * n) := by rw [Nat.mul_comm]
    simp only [Nat.mul_add, Nat.add_mul, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm, Nat.mul_one, Nat.one_mul, h1, h2] at *
    omega
