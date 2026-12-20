/- P1_PURE_LEAN_INIT reference solution (Aletheia 5-probe calibration suite).
   Pure-`Init` Lean 4.36.0, zero imports, zero sorry/axiom/native_decide.
   The identity 6 * (1^2 + ... + n^2) = n(n+1)(2n+1) is proved by induction;
   the inductive step is reduced, by explicit Nat rewrites, to a linear-in-atoms
   identity that `omega` closes exactly. -/

def sumSquares : Nat → Nat
  | 0 => 0
  | n + 1 => sumSquares n + (n + 1) * (n + 1)

theorem sumSquares_formula (n : Nat) : 6 * sumSquares n = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show 6 * (sumSquares k + (k + 1) * (k + 1)) = (k + 1) * (k + 1 + 1) * (2 * (k + 1) + 1)
    rw [Nat.mul_add 6 (sumSquares k) ((k + 1) * (k + 1)), ih]
    rw [Nat.mul_comm k (k + 1), Nat.mul_assoc (k + 1) k (2 * k + 1)]
    rw [Nat.mul_comm 6 ((k + 1) * (k + 1)), Nat.mul_assoc (k + 1) (k + 1) 6, Nat.mul_comm (k + 1) 6]
    rw [← Nat.mul_add (k + 1) (k * (2 * k + 1)) (6 * (k + 1))]
    rw [Nat.mul_assoc (k + 1) (k + 1 + 1) (2 * (k + 1) + 1)]
    show (k + 1) * (k * (2 * k + 1) + 6 * (k + 1)) = (k + 1) * ((k + 2) * (2 * k + 3))
    have hInner : k * (2 * k + 1) + 6 * (k + 1) = (k + 2) * (2 * k + 3) := by
      rw [Nat.mul_add k (2 * k) 1, Nat.mul_add 6 k 1,
          Nat.add_mul k 2 (2 * k + 3), Nat.mul_add k (2 * k) 3, Nat.mul_add 2 (2 * k) 3,
          ← Nat.mul_assoc 2 2 k]
      omega
    rw [hInner]
