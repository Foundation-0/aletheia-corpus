prelude
import Init.Grind
import Init.Grind.Ordered.Rat
open Lean.Grind Std
variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
example (x y : K) (h : x*y = 0) : x = 0 ∨ y = 0 := by
  have := @OrderedRing.mul_pos_iff K _ _ _ _ _ _ _ (a:=x) (b:=y)
  have := @OrderedRing.mul_neg_iff K _ _ _ _ _ _ _ (a:=x) (b:=y)
  grind
example (x y : K) (h : x^2 = y^2) : (x-y)*(x+y) = 0 := by grind
example (x : K) (h : 0 < x) : x ≠ 0 := by grind
example (x y : K) (h : x^2 - y^2 = 4) : 0 ≤ x^2-4 := by
  have := OrderedRing.sq_nonneg (a:=y)
  grind
#check OrderedRing.mul_pos_iff
#check OrderedRing.mul_neg_iff
#check NoNatZeroDivisors
#check NoZeroDivisors
#check OrderedRing.sq_pos
#check Rat.mul_right_cancel
#check Rat.mul_left_cancel
