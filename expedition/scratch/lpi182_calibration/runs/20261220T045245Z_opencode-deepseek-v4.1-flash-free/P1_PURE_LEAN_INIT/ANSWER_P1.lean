private theorem key (n : Nat) : n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares]
    rw [Nat.mul_add, ih]
    have h2 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
    rw [h2]
    have hL1 : n * (n + 1) * (2 * n + 1) = (n + 1) * (n * (2 * n + 1)) := by
      rw [Nat.mul_comm n (n + 1), Nat.mul_assoc]
    have hL2 : 6 * ((n + 1) * (n + 1)) = (n + 1) * (6 * (n + 1)) := by
      rw [Nat.mul_comm 6 ((n + 1) * (n + 1)), Nat.mul_assoc, Nat.mul_comm (n + 1) 6]
    calc
      n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1))
          = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by rw [hL1, hL2]
      _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := (Nat.mul_add (n + 1) (n * (2 * n + 1)) (6 * (n + 1))).symm
      _ = (n + 1) * ((n + 2) * (2 * n + 3)) := by rw [key n]
      _ = (n + 1) * (n + 2) * (2 * n + 3) := (Nat.mul_assoc (n + 1) (n + 2) (2 * n + 3)).symm
