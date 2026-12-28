import ExtremalRamsey
open ExtremalRamsey
theorem false2 : ∀ d : Fin 13, d.1 ∈ [1, 5, 8, 12] → ¬ ∃ z : Fin 13, z.1 * z.1 % 13 = d.1 := by
  decide +kernel
