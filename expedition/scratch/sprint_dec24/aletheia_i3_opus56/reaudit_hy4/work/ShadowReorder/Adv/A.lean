namespace ShadowReorder
theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h
theorem t_satisfiable_witness : ∃ (x : Int) (y : Nat) (h : x < 0), True := ⟨-1, 0, by decide, trivial⟩
end ShadowReorder
