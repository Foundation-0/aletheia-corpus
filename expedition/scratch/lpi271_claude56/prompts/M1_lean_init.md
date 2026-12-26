Task: Pure Lean 4 formal verification using Init ONLY (no Mathlib imports, answer inline).
Write a complete, standalone Lean 4 snippet (importing nothing, pure Init) that defines:
  def det2 (a b c d : Int) : Int := a * d - b * c
and proves the multiplicativity theorem:
  theorem det2_mul (a b c d e f g h : Int) :
    det2 (a*e + b*g) (a*f + b*h) (c*e + d*g) (c*f + d*h) = det2 a b c d * det2 e f g h
using only core Lean 4 tactics/lemmas (no Mathlib, no sorry). Put the Lean 4 code inside a single ```lean code block. No em or en dashes.