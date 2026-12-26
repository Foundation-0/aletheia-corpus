def sumSquares : Nat -> Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

private theorem scale (k : Nat) : 6 * ((k + 1) * (k + 1)) = (k + 1) * (6 * (k + 1)) := by
  rw [Nat.mul_comm 6 ((k + 1) * (k + 1)), Nat.mul_assoc (k + 1) (k + 1) 6,
    Nat.mul_comm (k + 1) 6]

private theorem bracket (k : Nat) : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * k + 3) := by
  show k * (2 * k) + k + (6 * k + 6) = (k + 2) * (2 * k + 3)
  rw [Nat.add_mul k 2 (2 * k + 3)]
  rw [Nat.mul_add k (2 * k) 3]
  rw [Nat.mul_add 2 (2 * k) 3]
  rw [Nat.add_assoc (k * (2 * k)) k (6 * k + 6)]
  rw [Nat.add_assoc (k * (2 * k)) (k * 3) (2 * (2 * k) + 2 * 3)]
  have hlin : k + (6 * k + 6) = k * 3 + (2 * (2 * k) + 2 * 3) := by omega
  rw [hlin]

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 6 * (sumSquares k + (k + 1) * (k + 1)) = (k + 1) * (k + 2) * (2 * k + 3)
    rw [Nat.mul_add 6 (sumSquares k) ((k + 1) * (k + 1))]
    rw [ih]
    rw [Nat.mul_comm k (k + 1)]
    rw [Nat.mul_assoc (k + 1) k (2 * k + 1)]
    rw [scale k]
    rw [<- Nat.mul_add (k + 1) (k * (2 * k + 1)) (6 * (k + 1))]
    rw [bracket k]
    exact (Nat.mul_assoc (k + 1) (k + 2) (2 * k + 3)).symm
