import Init
open Lean.Grind Std
#check Rat.inv_pos
#check Rat.inv_nonneg
#check Rat.inv_neg
#check Rat.div_pos
#check Rat.div_nonneg
#check Rat.div_eq_mul_inv
#check Rat.mul_inv
#check Rat.inv_mul_cancel
#check Rat.div_def
#check Rat.one_div_pos
#check Rat.div_pos_iff
#check Rat.pos_div
example : (0 : Rat) ≤ (1:Rat)/20 := by grind
example : (0 : Rat) ≤ (1:Rat)/20 := by
  have h : (0:Rat) < 20 := by grind
  exact Rat.inv_pos.mpr h
example : (0 : Rat) ≤ (8:Rat)/15 := by grind
example : (0 : Rat) ≤ (1:Rat)/20 := by
  have h : (0:Rat) < (20:Rat) := by grind
  have := Rat.inv_pos.mpr h
  grind
