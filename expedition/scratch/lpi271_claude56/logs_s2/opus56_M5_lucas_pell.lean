def V (P Q : Int) : Nat -> Int
  | 0 => 2
  | 1 => P
  | n + 2 => P * V P Q (n + 1) - Q * V P Q n

def U (P Q : Int) : Nat -> Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * U P Q (n + 1) - Q * U P Q n

theorem step_sq (P Q D a b c d : Int) :
    (P * a - Q * b) * (P * a - Q * b)
        - D * ((P * c - Q * d) * (P * c - Q * d))
      = P * (P * (a * a - D * (c * c)))
        - (P * (Q * (a * b - D * (c * d))) + P * (Q * (a * b - D * (c * d))))
        + Q * (Q * (b * b - D * (d * d))) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem step_mul (P Q D a b c d : Int) :
    (P * a - Q * b) * a - D * ((P * c - Q * d) * c)
      = P * (a * a - D * (c * c)) - Q * (a * b - D * (c * d)) := by
  simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  omega

theorem alg_mul (P Q q : Int) :
    P * (q * Q + q * Q + q * Q + q * Q) - Q * (P * q + P * q)
      = P * (q * Q) + P * (q * Q) := by
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem alg_sq (P Q q : Int) :
    P * (P * (q * Q + q * Q + q * Q + q * Q))
        - (P * (Q * (P * q + P * q)) + P * (Q * (P * q + P * q)))
        + Q * (Q * (q + q + q + q))
      = q * Q * Q + q * Q * Q + q * Q * Q + q * Q * Q := by
  simp only [Int.mul_add, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem lucas_inv (P Q D : Int) (hD : D = P * P - 4 * Q) (n : Nat) :
    (V P Q n * V P Q n - D * (U P Q n * U P Q n)
        = Q ^ n + Q ^ n + Q ^ n + Q ^ n) ∧
    (V P Q (n + 1) * V P Q n - D * (U P Q (n + 1) * U P Q n)
        = P * Q ^ n + P * Q ^ n) ∧
    (V P Q (n + 1) * V P Q (n + 1) - D * (U P Q (n + 1) * U P Q (n + 1))
        = Q ^ (n + 1) + Q ^ (n + 1) + Q ^ (n + 1) + Q ^ (n + 1)) := by
  induction n with
  | zero =>
    have e0 : Q ^ 0 = 1 := Int.pow_zero Q
    have e1 : Q ^ (0 + 1) = Q := by
      rw [Int.pow_succ, Int.pow_zero, Int.one_mul]
    refine ⟨?_, ?_, ?_⟩
    · show (2 : Int) * 2 - D * (0 * 0) = Q ^ 0 + Q ^ 0 + Q ^ 0 + Q ^ 0
      rw [e0]
      omega
    · show P * 2 - D * (1 * 0) = P * Q ^ 0 + P * Q ^ 0
      rw [e0]
      omega
    · show P * P - D * (1 * 1)
        = Q ^ (0 + 1) + Q ^ (0 + 1) + Q ^ (0 + 1) + Q ^ (0 + 1)
      rw [e1]
      omega
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hV : V P Q (n + 1 + 1) = P * V P Q (n + 1) - Q * V P Q n := rfl
    have hU : U P Q (n + 1 + 1) = P * U P Q (n + 1) - Q * U P Q n := rfl
    refine ⟨h3, ?_, ?_⟩
    · rw [hV, hU,
        step_mul P Q D (V P Q (n + 1)) (V P Q n) (U P Q (n + 1)) (U P Q n),
        h3, h2, Int.pow_succ Q n]
      exact alg_mul P Q (Q ^ n)
    · rw [hV, hU,
        step_sq P Q D (V P Q (n + 1)) (V P Q n) (U P Q (n + 1)) (U P Q n),
        h3, h2, h1, Int.pow_succ Q (n + 1), Int.pow_succ Q n]
      exact alg_sq P Q (Q ^ n)

theorem lucas_pell (P Q : Int) (n : Nat) :
    V P Q n * V P Q n - (P * P - 4 * Q) * (U P Q n * U P Q n) = 4 * Q ^ n := by
  have h := (lucas_inv P Q (P * P - 4 * Q) rfl n).1
  rw [h]
  omega
