import Init
open Lean.Grind Std
namespace P11
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (a b x : K) : (6*a^2+2*a*b)*x = 6*a^2*x+2*a*b*x := by grind

example (a b x : K) :
    3 * a ^ 2 + 6 * a * b * x + 3 * b ^ 2 * x ^ 2 + (2 * a ^ 2 * x + 4 * a * b * x ^ 2 + 2 * b ^ 2 * x ^ 3) -
        (a ^ 2 * x ^ 2 + 2 * a * b * x ^ 3 + b ^ 2 * x ^ 4) =
      3 * a ^ 2 + (6 * a ^ 2 + 2 * a * b) * x + (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2 +
          (4 * a * b - 2 * b ^ 2) * x ^ 3 + (-a * b - b ^ 2) * x ^ 4 := by
  simp only [add_mul, sub_mul, mul_add, mul_sub]
  grind

example (a b x : K) :
    3 * a ^ 2 + 6 * a * b * x + 3 * b ^ 2 * x ^ 2 + (2 * a ^ 2 * x + 4 * a * b * x ^ 2 + 2 * b ^ 2 * x ^ 3) -
        (a ^ 2 * x ^ 2 + 2 * a * b * x ^ 3 + b ^ 2 * x ^ 4) =
      3 * a ^ 2 + (6 * a ^ 2 + 2 * a * b) * x + (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2 +
          (4 * a * b - 2 * b ^ 2) * x ^ 3 + (-a * b - b ^ 2) * x ^ 4 := by
  grind

end P11
