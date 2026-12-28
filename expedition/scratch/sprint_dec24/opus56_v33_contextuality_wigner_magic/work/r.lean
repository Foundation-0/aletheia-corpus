variable {R : Type} [Lean.Grind.Ring R]
example (c : R) : (4 - c) + (4 + c) = 8 := by grind
example (c d: R) (h : c = 8): 8 + d = 8 → d = 0 := by grind
example (a b c : R) (e : 4 - a * b = 8) : a * b = -4 := by grind
example (a b c : R) (e : 4 - a = 8) : a = -4 := by grind
example (a b  : R) : (4 - a * b) + (4 + a*b) = 8 := by grind
example (a b  : R) : (4 - (a*b-b*a) * b) + (4 + (a*b-b*a)*b) = 8 := by grind
