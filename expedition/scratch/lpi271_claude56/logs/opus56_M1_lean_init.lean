def det2 (a b c d : Int) : Int := a * d - b * c

theorem det2_mul (a b c d e f g h : Int) :
    det2 (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h)
      = det2 a b c d * det2 e f g h := by
  unfold det2
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega
