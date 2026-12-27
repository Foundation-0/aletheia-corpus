open Lean.Grind Std
set_option autoImplicit false
section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem sq_nonneg' (x : K) : 0 ≤ x * x := by
  rcases Std.le_total (a := 0) (b := x) with h | h
  · exact OrderedRing.mul_nonneg h h
  · have := OrderedRing.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind
example (a b : K) (h : 0 ≤ a) (h' : 0 < b) : 0 < a + b := by grind
example (a b c : K) (h : 0 < b) (h2 : a * b = c) : a = c / b := by grind
example (x y : K) : (x+y)*(x+y) = x*x+2*x*y+y*y := by grind
example (a b k : K) (h : a * b = k * k) : (a+b)*(a+b) - 4*(k*k) = (a-b)*(a-b) := by grind
end
#synth Field Rat
#synth OrderedRing Rat
#synth IsLinearOrder Rat
#synth LawfulOrderLT Rat
#synth DecidableLE Rat
example : (3/5:Rat)*(1/3) + (1/7) ≤ 1 := by decide +kernel
#check @OrderedRing.mul_nonneg
#check @OrderedRing.mul_pos_of_pos_of_pos
