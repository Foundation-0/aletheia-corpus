import PackingGyroFab.Basic
open PackingGyroFab Quad
example (x y z : Quad 5) (h : x < y) (h2 : y ≤ z) : 0 < z - x + 1 := by grind
example (x y : Quad 5) (h : x * y = 1) : y * x * x = x := by grind
example (x y : Quad 5) (h : y ≠ 0) : x / y * y = x := by grind
example (x : Quad 5) (h : 2 * x < 1) : x < 1/2 := by grind
example : (⟨1/2,1/2⟩ : Quad 5) * ⟨1/2,1/2⟩ = ⟨1/2,1/2⟩ + 1 := by decide +kernel
example : (⟨1/2,1/2⟩ : Quad 5) < 2 := by decide +kernel
