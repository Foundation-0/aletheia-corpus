def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

private theorem key_identity (n : Nat) : n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
  simp only [Nat.mul_add, Nat.add_mul]
  omega

private theorem step_identity (n : Nat) : n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) = (n + 1) * (n + 2) * (2 * n + 3) := by
  have h1 : n * (n + 1) * (2 * n + 1) = (n + 1) * (n * (2 * n + 1)) := by
    calc
      n * (n + 1) * (2 * n + 1) = n * ((n + 1) * (2 * n + 1)) := by rw [Nat.mul_assoc]
      _ = n * ((2 * n + 1) * (n + 1)) := by rw [Nat.mul_comm (n + 1) (2 * n + 1)]
      _ = (n * (2 * n + 1)) * (n + 1) := by rw [Nat.mul_assoc]
      _ = (n + 1) * (n * (2 * n + 1)) := by rw [Nat.mul_comm]
  have h2 : 6 * ((n + 1) * (n + 1)) = (n + 1) * (6 * (n + 1)) := by
    calc
      6 * ((n + 1) * (n + 1)) = (6 * (n + 1)) * (n + 1) := by rw [Nat.mul_assoc]
      _ = (n + 1) * (6 * (n + 1)) := by rw [Nat.mul_comm]
  calc
    n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by rw [h1, h2]
    _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by exact (Nat.mul_add _ _ _).symm
    _ = (n + 1) * ((n + 2) * (2 * n + 3)) := by rw [key_identity n]
    _ = (n + 1) * (n + 2) * (2 * n + 3) := by rw [Nat.mul_assoc]

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares]
    rw [Nat.mul_add 6 (sumSquares n) ((n + 1) * (n + 1))]
    rw [ih]
    exact step_identity n
