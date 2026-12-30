import Init
open Lean.Grind
variable {K : Type} [Field K]
example (a b c : K) : (a + b) * c = a * c + b * c := by grind
example (a b : K) (h : b ≠ 0) : a / b * b = a := Field.div_mul_cancel h
example : (0:K) ≠ 1 := Field.zero_ne_one
example (x1 x2 y1 y2 z1 z2 : K) :
  (x1 + x2) * (y1 + y2) * z1 + x1 * y1 * (z2 - z1) = x1*y1*z2 + x1*y2*z1 + x2*y1*z1 + x2*y2*z1 := by grind
#check @Field.mul_inv_cancel
#check @Semiring.mul_zero
#check @CommRing
