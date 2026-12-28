import FiniteGroupsSylow.Soundness
open FiniteGroupsSylow
example : (check ⟨1,[[8,0,0],[0, 1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 0, 7, 4, 5, 6, 2, 3, 0, 1, 6, 7, 4, 5, 3, 0, 1, 2, 5, 6, 7, 4, 4, 5, 6, 7, 0, 1, 2, 3, 5, 6, 7, 4, 3, 0, 1, 2, 6, 7, 4, 5, 2, 3, 0, 1, 7, 4, 5, 6, 1, 2, 3, 0],[0, 3, 2, 1, 4, 5, 6, 7]]⟩).code = 0 := by decide +kernel
