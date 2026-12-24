prelude
import Init.Grind.Ordered.Rat
import Init.Grind
example (a b : Rat) : (a+b)^2 = a^2+2*a*b+b^2 := by grind
example (a b : Rat) (h : a ≤ b) : a+1 ≤ b+1 := by grind
