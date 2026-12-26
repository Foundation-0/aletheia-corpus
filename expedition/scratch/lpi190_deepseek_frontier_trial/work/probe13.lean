import Init
open Lean.Grind Std
namespace P13
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

example (A B C : K) :
    A * B ^ 2 - B * (B * (2 * A)) + C * (2 * A) ^ 2 = A * (4 * A * C - B ^ 2) := by
  grind

example (m0 m1 m2 m3 m4 A B C : K) (h : m0 * 3 + 2*m1 - m2 = A) :
    (3 * m0 + 2 * m1 - m2) * B ^ 2
      - (2 * m3 - 4 * m2 - 6 * m1) * B * (2 * A)
      + (3 * m2 + 2 * m3 - m4) * (2 * A) ^ 2
    = A * (4 * A * C - B ^ 2) := by
  grind

example (m1 m2 m3 m4 b c : K) (h0 : (1:K) = 1) :
    (-(b * m1 + c * m2))^2 + 2 * (-(b * m1 + c * m2)) * b * m1
      + (2 * (-(b * m1 + c * m2)) * c + b^2) * m2
      + 2 * b * c * m3 + c^2 * m4
    = b^2 * (m2 - m1^2) + 2*b*c*(m3 - m1*m2) + c^2*(m4 - m2^2) := by
  grind

example (m1 m2 m3 m4 d e f : K)
    (hd : d = m2 - m1^2) (he : e = m3 - m1*m2) (hf : f = m4 - m2^2) :
    d * (-e)^2 + 2 * e * (-e) * d + f * d^2 = d * (f * d - e^2) := by
  grind

example (m1 m2 m3 m4 d e f : K)
    (hd : d = m2 - m1^2) (he : e = m3 - m1*m2) (hf : f = m4 - m2^2) :
    f * d - e^2 = d * m4 - (m3^2 - 2*m1*m2*m3 + m2^3) := by
  grind

end P13
