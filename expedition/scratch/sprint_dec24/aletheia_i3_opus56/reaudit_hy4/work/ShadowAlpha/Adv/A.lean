namespace ShadowAlpha
theorem t (x : Nat) (x : Int) (h : x < 0) : x < 0 := h
theorem t_satisfiable_witness : ∃ (x : Nat) (y : Int) (h : y < 0), True := ⟨0, -1, by decide, trivial⟩
end ShadowAlpha
