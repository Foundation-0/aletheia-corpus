import Init

example (a b : Rat) : (a+b)^2 = a^2 + 2*a*b + b^2 := by ring
example (a : Rat) : 0 ≤ a^2 := by
  have h : a^2 = a*a := by ring
  rw [h]
  by_cases hh : 0 ≤ a
  · exact Rat.mul_nonneg hh hh
  · have hn : 0 ≤ -a := by grind
    have := Rat.mul_nonneg hn hn
    grind
example (a : Nat) : a + 0 = a := by omega
example (a : Rat) : a - a = 0 := by simp
example : (3 : Rat) = 3 := by decide
example (a b : Rat) (h : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a + b := by grind
example (a b c : Rat) (h : a = b + c) : a - c = b := by grind
#check Rat.mul_nonneg
#check Rat.add_nonneg
#check Rat.div_nonneg
#check Rat.mul_pos
#check Rat.le_of_mul_le_mul_left
#check Rat.mul_le_mul_of_nonneg_left
#check Rat.pow_nonneg
#check Rat.sq_eq_zero
