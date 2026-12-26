def det2 (a b c d : Int) : Int := a * d - b * c

theorem det2_mul (a b c d e f g h : Int) :
    det2 (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h)
      = det2 a b c d * det2 e f g h := by
  unfold det2
  -- Expand into a sum of signed monomials and put the factors of each monomial in a canonical order
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_add, Int.neg_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  -- Each distinct monomial is now an opaque atom, so the goal is linear
  omega
