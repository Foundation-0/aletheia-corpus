open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
example {a b c : K} (hc : 0 < c) (h : a ≤ b/c) : c * a ≤ c * (b/c) → a * c ≤ b := by
  intro h; have : c * (b / c) = b := by grind
  grind
example {b c : K} (hc : 0 < c)  : c * (b/c) = b := by grind
example {b c : K} (hc : 0 < c)  : c * (b/c) = b := by have : c ≠ 0 := by grind
                                                      grind
