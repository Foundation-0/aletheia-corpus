open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
theorem sf1 (a b : K) (h : 0 < b) : 0 < -(-b) := by grind
theorem sf2 (a b : K) (ha: 0 < a) (h : -2 * b ≠ 0) : 0 < -2 * b * (a / (-2 * b)) := by grind
theorem sf3 (a b : K) (ha: 0 < a) (h : b ≠ 0) : 0 < -2 * b * (a / (-2 * b)) := by grind
theorem sf4 (c a : K) (ha: 0 < a) (h : c ≠ 0) : 0 < c * (a / c) := by grind
theorem sf5 (c a : K) (h : c ≠ 0) : c * (a / c) = a := by grind
