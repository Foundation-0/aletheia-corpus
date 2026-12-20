def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

private theorem n_two_mul (n : Nat) : n * (2 * n) = 2 * (n * n) := by
  rw [Nat.mul_comm n (2 * n), Nat.mul_assoc]

private theorem quad (n : Nat) :
    n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
  have hL : n * (2 * n + 1) + 6 * (n + 1) = 2 * (n * n) + 7 * n + 6 := by
    rw [Nat.mul_add, Nat.mul_add 6 n 1, Nat.mul_one, n_two_mul]
    omega
  have hR : (n + 2) * (2 * n + 3) = 2 * (n * n) + 7 * n + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add 2 (2 * n) 3, n_two_mul]
    omega
  rw [hL, hR]

private theorem step (n : Nat) :
    n * (n + 1) * (2 * n + 1) + 6 * (n + 1) * (n + 1)
      = (n + 1) * (n + 2) * (2 * n + 3) := by
  calc
    n * (n + 1) * (2 * n + 1) + 6 * (n + 1) * (n + 1)
        = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by
          rw [Nat.mul_comm n (n + 1), Nat.mul_assoc, Nat.mul_comm (6 * (n + 1)) (n + 1)]
    _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by
          exact (Nat.mul_add (n + 1) (n * (2 * n + 1)) (6 * (n + 1))).symm
    _ = (n + 1) * ((n + 2) * (2 * n + 3)) := by rw [quad]
    _ = (n + 1) * (n + 2) * (2 * n + 3) := by rw [Nat.mul_assoc]

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumSquares]
    rw [Nat.mul_add, ih]
    have hn : n + 1 + 1 = n + 2 := by rw [Nat.add_assoc]
    have h2 : 2 * (n + 1) + 1 = 2 * n + 3 := by
      simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    have h : (n + 1) * (n + 1 + 1) * (2 * (n + 1) + 1)
        = (n + 1) * (n + 2) * (2 * n + 3) := by
      rw [hn, h2]
    rw [h, ← Nat.mul_assoc 6 (n + 1) (n + 1)]
    exact step n
