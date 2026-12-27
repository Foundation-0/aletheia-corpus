open Lean.Grind
example (a b c : Rat) (h : a < b) (hc : 0 < c) (h2 : 0 < (b-a)*c) : a*c < b*c := by grind
example (a b : Rat) (h : a*a + a*b + b*b = 0) (h2: (2*a+b)*(2*a+b) ≥ 0) (h3 : 0 ≤ b*b) : b*b = 0 := by grind
example (a b : Rat) (hb : b ≠ 0) : (a / b) * b = a := by grind
example (a b c: Rat) (hb : b ≠ 0) (hc : c + b ≠ 0): a / b - a/(c+b) = a*c/(b*(c+b)) := by grind
section
variable {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
example (a b c : K) (h : a < b) (hc : 0 < c) (h2 : 0 < (b-a)*c) : a*c < b*c := by grind
example (a b : K) (hb : 0 < b) : (a / b) * b = a := by grind
end
#check @Rat.mul_nonneg
#check @Rat.mul_pos
#check @Lean.Grind.OrderedRing.mul_nonneg
#check @Lean.Grind.OrderedRing.mul_pos
#print Lean.Grind.CommRing
#print Lean.Grind.Ring
#print Lean.Grind.Semiring
#print Lean.Grind.OrderedRing
#print Std.IsLinearOrder
#print Std.LawfulOrderLT
#print Lean.Grind.Field
#print Lean.Grind.OrderedAdd
#print Std.IsPreorder
example : (7/3 : Rat) < 5/2 := by decide +kernel
example : ∀ x y : Fin 5, x.val * y.val < 17 := by decide +kernel
#check @List.length_filter_le
#check @List.Nodup
#check Nat.sqrt
