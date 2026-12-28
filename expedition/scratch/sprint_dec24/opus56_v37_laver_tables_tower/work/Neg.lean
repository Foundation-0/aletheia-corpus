import LaverTablesTower
open LaverTablesTower
-- each must fail
example : per 4 1 = 8 := per_cert 4 1 8 (by decide +kernel)
example : per 3 2 = 2 := per_cert 3 2 2 (by decide +kernel)
example : (∃ op, CyclicLD 12 op) := (cyclicLD_exists_iff (by omega)).2 ⟨3, by decide⟩
example : ∀ a b v : A 1, v ≠ A.mul a b → ¬ A.LD (A.mutate a b v) := by decide +kernel
example : (List.range 4).map (fun j => laverMul 4 1 (j + 1)) = [2, 4, 6, 0] := by rw [first_row_four]; decide
