def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

private theorem quad (n : Nat) :
    n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
  rw [Nat.mul_add n (2 * n) 1]
  rw [Nat.mul_add (n + 2) (2 * n) 3]
  rw [Nat.add_mul n 2 (2 * n)]
  rw [Nat.mul_add 6 n 1]
  rw [Nat.add_mul n 2 3]
  omega

private theorem step (n : Nat) :
    n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) =
      (n + 1) * (n + 2) * (2 * (n + 1) + 1) := by
  have hfac1 : n * (n + 1) * (2 * n + 1) =
      (n + 1) * (n * (2 * n + 1)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm]
  have hfac2 : 6 * ((n + 1) * (n + 1)) =
      (n + 1) * (6 * (n + 1)) := by
    rw [Nat.mul_left_comm]
  rw [hfac1, hfac2, ← Nat.mul_add]
  rw [quad n]
  rw [Nat.mul_assoc (n + 1) (n + 2) (2 * (n + 1) + 1)]
  have h2 : 2 * (n + 1) + 1 = 2 * n + 3 := by
    rw [Nat.mul_add 2 n 1]
  rw [h2]

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumSquares]
    rw [Nat.mul_add, ih]
    exact step n
