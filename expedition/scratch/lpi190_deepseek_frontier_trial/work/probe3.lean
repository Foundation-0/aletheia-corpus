import Init
open Lean.Grind Std
#check Lean.Grind.Real
#check Lean.Grind.Field
#check Lean.Grind.Ring
#check Lean.Grind.OrderedRing
#check Lean.Grind.IsLinearOrder
#check Lean.Grind.LawfulOrderLT
#check Lean.Grind.CommRing
#check Lean.Grind.Algebraic
#check Rat.instField
#check (inferInstance : Field Rat)
#check (inferInstance : OrderedRing Rat)
#check (inferInstance : IsLinearOrder Rat)
example (a b : Rat) : (a+b)^2 = a^2 + 2*a*b + b^2 := by grind
example (a b : Rat) : a*b = b*a := by grind
example (a : Rat) : a - a = 0 := by grind
example (a b : Rat) (h : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a*b := by grind
example (a : Rat) : a^2 = a*a := by grind
example (a : Rat) : 0 ≤ a^2 := by
  have := Rat.mul_nonneg (show 0 ≤ a ∨ a ≤ 0 from by grind) (by grind)
  grind
