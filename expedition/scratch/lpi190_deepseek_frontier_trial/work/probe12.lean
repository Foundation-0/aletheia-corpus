import Init
open Lean.Grind Std
namespace P12
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (a b x : K) :
    3 * a ^ 2 + 6 * a * b * x + 3 * b ^ 2 * x ^ 2 + (2 * a ^ 2 * x + 4 * a * b * x ^ 2 + 2 * b ^ 2 * x ^ 3) -
        (a ^ 2 * x ^ 2 + 2 * a * b * x ^ 3 + b ^ 2 * x ^ 4) =
      3 * a ^ 2 + (6 * a ^ 2 + 2 * a * b) * x + (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2 +
          (4 * a * b - 2 * b ^ 2) * x ^ 3 + (-a * b - b ^ 2) * x ^ 4 := by
  have e1 : (6 * a ^ 2 + 2 * a * b) * x = 6 * a ^ 2 * x + 2 * a * b * x := by grind
  have e2 : (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2 =
      2 * a ^ 2 * x ^ 2 + 6 * a * b * x ^ 2 - 3 * b ^ 2 * x ^ 2 := by grind
  have e3 : (4 * a * b - 2 * b ^ 2) * x ^ 3 =
      4 * a * b * x ^ 3 - 2 * b ^ 2 * x ^ 3 := by grind
  have e4 : (-a * b - b ^ 2) * x ^ 4 = -a * b * x ^ 4 - b ^ 2 * x ^ 4 := by grind
  rw [e1, e2, e3, e4]
  grind

end P12
