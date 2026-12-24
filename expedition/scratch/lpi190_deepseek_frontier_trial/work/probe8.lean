import Init
open Lean.Grind Std

namespace P8
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (x a b c : K) :
    (a + b*x + c*x^2)^2 =
      a^2 + 2*a*b*x + (2*a*c + b^2)*x^2 + 2*b*c*x^3 + c^2*x^4 := by grind

example (x a b c : K) :
    (a + b*x + c*x^2)^2 =
      a^2*x^0 + 2*a*b*x^1 + (2*a*c + b^2)*x^2 + 2*b*c*x^3 + c^2*x^4 := by
  simp only [pow_zero, pow_one]
  grind

example (x a b : K) :
    x * ((x+1)*(3-x)) * (a+b*x)^2 =
      3*a^2*x + (6*a^2+2*a*b)*x^2 + (2*a^2+6*a*b-3*b^2)*x^3
        + (4*a*b-2*b^2)*x^4 + (-a*b-b^2)*x^5 := by grind

example (x a b : K) :
    x * ((x+1)*(3-x)) * (a+b*x)^2 =
      3*a^2*(x*x^0) + (6*a^2+2*a*b)*(x*x^1) + (2*a^2+6*a*b-3*b^2)*(x*x^2)
        + (4*a*b-2*b^2)*(x*x^3) + (-a*b-b^2)*(x*x^4) := by
  simp only [pow_zero, pow_one]
  grind

example (x a b : K) :
    x * ((x+1)*(3-x)) * (a+b*x)*(a+b*x) =
      3*a^2*(x*x^0) + (6*a^2+2*a*b)*(x*x^1) + (2*a^2+6*a*b-3*b^2)*(x*x^2)
        + (4*a*b-2*b^2)*(x*x^3) + (-a*b-b^2)*(x*x^4) := by
  simp only [pow_zero, pow_one]
  grind

example (x a b : K) :
    x * ((x+1)*(3-x)) * (a+b*x)*(a+b*x) =
      3*a^2*x + (6*a^2+2*a*b)*x*x + (2*a^2+6*a*b-3*b^2)*x*x*x
        + (4*a*b-2*b^2)*x*x*x*x + (-a*b-b^2)*x*x*x*x*x := by grind

end P8
