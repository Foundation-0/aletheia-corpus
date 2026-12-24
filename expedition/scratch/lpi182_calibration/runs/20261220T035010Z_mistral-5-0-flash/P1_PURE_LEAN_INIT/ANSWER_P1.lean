def sumSquares : Nat -> Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

private theorem lhs_expand (n : Nat) : n * (2 * n + 1) + 6 * (n + 1) = 2 * (n * n) + 7 * n + 6 := by
  calc
    n * (2 * n + 1) + 6 * (n + 1)
        = (n * (2 * n) + n * 1) + (6 * n + 6 * 1) := by
          rw [Nat.mul_add n (2 * n) 1, Nat.mul_add 6 n 1]
    _ = (n * (2 * n) + n) + (6 * n + 6) := by rw [Nat.mul_one n, Nat.mul_one 6]
    _ = ((2 * n) * n + n) + (6 * n + 6) := by rw [Nat.mul_comm n (2 * n)]
    _ = (2 * (n * n) + n) + (6 * n + 6) := by rw [Nat.mul_assoc 2 n n]
    _ = 2 * (n * n) + n + 6 * n + 6 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 2 * (n * n) + (n + 6 * n) + 6 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 2 * (n * n) + (1 * n + 6 * n) + 6 := by rw [Nat.one_mul n]
    _ = 2 * (n * n) + ((1 + 6) * n) + 6 := by rw [Nat.add_mul 1 6 n]
    _ = 2 * (n * n) + 7 * n + 6 := by rw [show (1 : Nat) + 6 = 7 by decide]

private theorem rhs_expand (n : Nat) : (n + 2) * (2 * n + 3) = 2 * (n * n) + 7 * n + 6 := by
  calc
    (n + 2) * (2 * n + 3)
        = (n + 2) * (2 * n) + (n + 2) * 3 := by rw [Nat.mul_add (n + 2) (2 * n) 3]
    _ = (n * (2 * n) + 2 * (2 * n)) + (n * 3 + 2 * 3) := by
          rw [Nat.add_mul n 2 (2 * n), Nat.add_mul n 2 3]
    _ = ((2 * n) * n + 2 * (2 * n)) + (n * 3 + 2 * 3) := by rw [Nat.mul_comm n (2 * n)]
    _ = (2 * (n * n) + 2 * (2 * n)) + (n * 3 + 2 * 3) := by rw [Nat.mul_assoc 2 n n]
    _ = (2 * (n * n) + (2 * 2) * n) + (n * 3 + 2 * 3) := by rw [Nat.mul_assoc 2 2 n]
    _ = (2 * (n * n) + 4 * n) + (n * 3 + 2 * 3) := by rw [show (2 : Nat) * 2 = 4 by decide]
    _ = (2 * (n * n) + 4 * n) + (3 * n + 2 * 3) := by rw [Nat.mul_comm n 3]
    _ = (2 * (n * n) + 4 * n) + (3 * n + 6) := by rw [show (2 : Nat) * 3 = 6 by decide]
    _ = 2 * (n * n) + 4 * n + 3 * n + 6 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 2 * (n * n) + (4 * n + 3 * n) + 6 := by
      simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 2 * (n * n) + ((4 + 3) * n) + 6 := by rw [Nat.add_mul 4 3 n]
    _ = 2 * (n * n) + 7 * n + 6 := by rw [show (4 : Nat) + 3 = 7 by decide]

private theorem key_lemma (n : Nat) : n * (2 * n + 1) + 6 * (n + 1) = (n + 2) * (2 * n + 3) := by
  rw [lhs_expand n, rhs_expand n]

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero =>
      simp [sumSquares]
  | succ n ih =>
      rw [sumSquares]
      rw [Nat.mul_add]
      rw [ih]
      have h1 : n + 1 + 1 = n + 2 := by omega
      have h2 : 2 * (n + 1) + 1 = 2 * n + 3 := by omega
      rw [h1, h2]
      calc
        n * (n + 1) * (2 * n + 1) + 6 * ((n + 1) * (n + 1))
            = ((n + 1) * n) * (2 * n + 1) + 6 * ((n + 1) * (n + 1)) := by
              rw [Nat.mul_comm n (n + 1)]
        _ = (n + 1) * (n * (2 * n + 1)) + 6 * ((n + 1) * (n + 1)) := by
              rw [Nat.mul_assoc (n + 1) n (2 * n + 1)]
        _ = (n + 1) * (n * (2 * n + 1)) + ((6 * (n + 1)) * (n + 1)) := by
              rw [Nat.mul_assoc 6 (n + 1) (n + 1)]
        _ = (n + 1) * (n * (2 * n + 1)) + ((n + 1) * 6 * (n + 1)) := by
              rw [Nat.mul_comm 6 (n + 1)]
        _ = (n + 1) * (n * (2 * n + 1)) + (n + 1) * (6 * (n + 1)) := by
              rw [Nat.mul_assoc (n + 1) 6 (n + 1)]
        _ = (n + 1) * (n * (2 * n + 1) + 6 * (n + 1)) := by
              rw [Nat.mul_add (n + 1) (n * (2 * n + 1)) (6 * (n + 1))]
        _ = (n + 1) * ((n + 2) * (2 * n + 3)) := by rw [key_lemma n]
        _ = (n + 1) * (n + 2) * (2 * n + 3) := by rw [Nat.mul_assoc (n + 1) (n + 2) (2 * n + 3)]
