import Init
open Lean.Grind Std
namespace P9
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (x a b : K) : (a + b*x)^2 = a^2 + 2*a*b*x + b^2*x^2 := by grind

example (x a b : K) :
    (3 + 2*x - x^2) * (a^2 + 2*a*b*x + b^2*x^2) =
      3*a^2 + (6*a^2 + 2*a*b)*x + (2*a^2 + 6*a*b - 3*b^2)*x^2
        + (4*a*b - 2*b^2)*x^3 + (-a*b - b^2)*x^4 := by
  have h1 : 3 * (a^2 + 2*a*b*x + b^2*x^2) =
      3*a^2 + 6*a*b*x + 3*b^2*x^2 := by grind
  have h2 : (2*x) * (a^2 + 2*a*b*x + b^2*x^2) =
      2*a^2*x + 4*a*b*x^2 + 2*b^2*x^3 := by grind
  have h3 : (x^2) * (a^2 + 2*a*b*x + b^2*x^2) =
      a^2*x^2 + 2*a*b*x^3 + b^2*x^4 := by grind
  grind

example (x a b : K) :
    (3 + 2*x - x^2) * (a^2 + 2*a*b*x + b^2*x^2) =
      3*a^2 + (6*a^2 + 2*a*b)*x + (2*a^2 + 6*a*b - 3*b^2)*x^2
        + (4*a*b - 2*b^2)*x^3 + (-a*b - b^2)*x^4 := by
  have h0 : (3 + 2*x - x^2) = 3 + 2*x + (-x^2) := by grind
  rw [h0]
  grind

example (x a b : K) :
    ((x + 1) * (3 - x)) * (a + b * x) ^ 2 =
      3 * a ^ 2 + (6 * a ^ 2 + 2 * a * b) * x
        + (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2
        + (4 * a * b - 2 * b ^ 2) * x ^ 3 + (-a * b - b ^ 2) * x ^ 4 := by
  have hb : ((x + 1) * (3 - x)) = 3 + 2*x - x^2 := by grind
  have hs : (a + b * x)^2 = a^2 + 2*a*b*x + b^2*x^2 := by grind
  rw [hb, hs]
  have h1 : 3 * (a^2 + 2*a*b*x + b^2*x^2) =
      3*a^2 + 6*a*b*x + 3*b^2*x^2 := by grind
  have h2 : (2*x) * (a^2 + 2*a*b*x + b^2*x^2) =
      2*a^2*x + 4*a*b*x^2 + 2*b^2*x^3 := by grind
  have h3 : (x^2) * (a^2 + 2*a*b*x + b^2*x^2) =
      a^2*x^2 + 2*a*b*x^3 + b^2*x^4 := by grind
  grind

end P9
