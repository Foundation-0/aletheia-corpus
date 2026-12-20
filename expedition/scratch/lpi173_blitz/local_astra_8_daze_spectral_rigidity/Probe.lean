import Init
#check Rat.mul_self_nonneg
#check Rat.mul_pos
#check Rat.div_mul_cancel
#check Rat.mul_div_cancel
#check Rat.mul_eq_zero
#check Rat.div_nonneg
#check Rat.mul_nonneg
#check Rat.lt_or_gt_of_ne
#check Rat.le_antisymm
#check Rat.div_pos
#check Rat.eq_div_iff
example (a b : Rat) : (a+b)^2 = a^2+2*a*b+b^2 := by grind
example (a b : Int) : (a+b)^2 = a^2+2*a*b+b^2 := by grind
