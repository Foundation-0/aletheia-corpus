#check @Int.mul_neg_of_neg_of_pos
#check @Int.lt_of_mul_lt_mul_right
#check @Int.mul_neg
#check @Int.neg_mul
#check @Int.mul_eq_zero
example (a : Int) (h : 0 ≤ a) : a ≤ (a.toNat : Int) := by omega
