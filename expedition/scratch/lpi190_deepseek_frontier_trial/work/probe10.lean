import Init
open Lean.Grind Std
namespace P10
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (x a b : K) :
    ((x + 1) * (3 - x)) * (a + b * x) ^ 2 =
      3 * a ^ 2 + (6 * a ^ 2 + 2 * a * b) * x
        + (2 * a ^ 2 + 6 * a * b - 3 * b ^ 2) * x ^ 2
        + (4 * a * b - 2 * b ^ 2) * x ^ 3 + (-a * b - b ^ 2) * x ^ 4 := by
  have hb : ((x + 1) * (3 - x)) = 3 + 2*x - x^2 := by grind
  have hs : (a + b * x)^2 = a^2 + 2*a*b*x + b^2*x^2 := by grind
  rw [hb, hs]
  let A : K := a^2 + 2*a*b*x + b^2*x^2
  have hA : (3 + 2*x - x^2) * A = 3*A + (2*x)*A - (x^2)*A := by grind
  have h1 : 3*A = 3*a^2 + 6*a*b*x + 3*b^2*x^2 := by unfold A; grind
  have h2 : (2*x)*A = 2*a^2*x + 4*a*b*x^2 + 2*b^2*x^3 := by unfold A; grind
  have h3 : (x^2)*A = a^2*x^2 + 2*a*b*x^3 + b^2*x^4 := by unfold A; grind
  change (3 + 2*x - x^2) * A = _
  rw [hA, h1, h2, h3]
  grind

end P10
