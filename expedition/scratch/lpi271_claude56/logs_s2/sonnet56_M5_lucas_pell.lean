def V (P Q : Int) : Nat → Int
  | 0 => 2
  | 1 => P
  | n + 2 => P * V P Q (n + 1) - Q * V P Q n

def U (P Q : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => P * U P Q (n + 1) - Q * U P Q n

theorem my_mul_left_comm (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

theorem my_four_mul (x : Int) : 4 * x = x + x + x + x := by
  omega

-- Step for the invariant: a = U (n+1), b = U n
theorem alg_cassini (P Q a b : Int) :
    (P * a - Q * b) * (P * a - Q * b) - P * ((P * a - Q * b) * a) + Q * (a * a)
      = Q * (a * a - P * (a * b) + Q * (b * b)) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
    my_mul_left_comm]
  omega

-- Step for V in terms of U: a = U (n+1), b = U n
theorem alg_V (P Q a b : Int) :
    P * ((P * a - Q * b) + (P * a - Q * b) - P * a) - Q * (a + a - P * b)
      = (P * (P * a - Q * b) - Q * a) + (P * (P * a - Q * b) - Q * a)
        - P * (P * a - Q * b) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
    my_mul_left_comm]
  omega

-- Final identity: a = U (n+1), b = U n
theorem alg_final (P Q a b : Int) :
    (a + a - P * b) * (a + a - P * b) - (P * P - (Q + Q + Q + Q)) * (b * b)
      = (a * a - P * (a * b) + Q * (b * b))
        + (a * a - P * (a * b) + Q * (b * b))
        + (a * a - P * (a * b) + Q * (b * b))
        + (a * a - P * (a * b) + Q * (b * b)) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_add, Int.neg_neg, Int.mul_assoc, Int.mul_comm,
    my_mul_left_comm]
  omega

theorem V_via_U (P Q : Int) (n : Nat) :
    V P Q n = U P Q (n + 1) + U P Q (n + 1) - P * U P Q n ∧
    V P Q (n + 1) = U P Q (n + 2) + U P Q (n + 2) - P * U P Q (n + 1) := by
  induction n with
  | zero =>
    constructor
    · show (2 : Int) = 1 + 1 - P * 0
      rw [Int.mul_zero]
      rfl
    · show P = (P * 1 - Q * 0) + (P * 1 - Q * 0) - P * 1
      rw [Int.mul_one, Int.mul_zero]
      omega
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h2 : U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := rfl
    have h3 : U P Q (n + 3) = P * U P Q (n + 2) - Q * U P Q (n + 1) := rfl
    show P * V P Q (n + 1) - Q * V P Q n
      = U P Q (n + 3) + U P Q (n + 3) - P * U P Q (n + 2)
    rw [ih.1, ih.2, h3, h2]
    exact alg_V P Q (U P Q (n + 1)) (U P Q n)

theorem U_cassini (P Q : Int) (n : Nat) :
    U P Q (n + 1) * U P Q (n + 1) - P * (U P Q (n + 1) * U P Q n)
      + Q * (U P Q n * U P Q n) = Q ^ n := by
  induction n with
  | zero =>
    show (1 : Int) * 1 - P * (1 * 0) + Q * (0 * 0) = Q ^ 0
    simp [Int.pow_zero]
  | succ n ih =>
    have h2 : U P Q (n + 2) = P * U P Q (n + 1) - Q * U P Q n := rfl
    show U P Q (n + 2) * U P Q (n + 2) - P * (U P Q (n + 2) * U P Q (n + 1))
      + Q * (U P Q (n + 1) * U P Q (n + 1)) = Q ^ (n + 1)
    rw [h2, alg_cassini P Q (U P Q (n + 1)) (U P Q n), ih, Int.pow_succ]
    exact Int.mul_comm _ _

theorem lucas_pell (P Q : Int) (n : Nat) :
    V P Q n * V P Q n - (P * P - 4 * Q) * (U P Q n * U P Q n) = 4 * Q ^ n := by
  rw [(V_via_U P Q n).1, ← U_cassini P Q n, my_four_mul Q, my_four_mul]
  exact alg_final P Q (U P Q (n + 1)) (U P Q n)

#print axioms lucas_pell
