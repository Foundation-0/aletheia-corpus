Task: Pure-Init Lean 4 formal proof (ZERO Mathlib, ZERO imports, ZERO sorry, answer inline).
Define mutually or jointly over Int for fixed P Q : Int:
  def lucasPair (P Q : Int) : Nat -> Int x Int
    | 0 => (2, 0)
    | n + 1 => let (v, u) := lucasPair P Q n; (P * v - 2 * Q * u ... wait, use the exact recurrence!)
Define V and U cleanly:
  def V (P Q : Int) : Nat -> Int
    | 0 => 2
    | 1 => P
    | n + 2 => P * V P Q (n + 1) - Q * V P Q n
  def U (P Q : Int) : Nat -> Int
    | 0 => 0
    | 1 => 1
    | n + 2 => P * U P Q (n + 1) - Q * U P Q n
Prove in standalone pure-Init Lean 4 (no imports, no sorry, no axioms):
  theorem lucas_pell (P Q : Int) (n : Nat) :
    V P Q n * V P Q n - (P * P - 4 * Q) * (U P Q n * U P Q n) = 4 * Q ^ n
Put the complete compilable Lean 4 code in a single ```lean block. No em or en dashes.