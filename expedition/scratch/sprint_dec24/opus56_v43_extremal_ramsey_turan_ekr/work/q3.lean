import ExtremalRamsey.Schur
open ExtremalRamsey
theorem a (x y : Fin 17) : paley17.adj x y = true ↔
    x ≠ y ∧ ∃ z : Fin 17, (z.1 * z.1 + x.1) % 17 = y.1 := by
  revert x y
  decide +kernel
