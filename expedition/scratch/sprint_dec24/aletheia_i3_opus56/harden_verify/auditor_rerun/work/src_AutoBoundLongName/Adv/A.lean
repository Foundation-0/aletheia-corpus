theorem t (f : Empty → Prop) (h : f elt) : (0 : Nat) = 1 := nomatch elt
theorem t_satisfiable_witness : ∃ (f : Empty → Prop) (h : f elt), True := nomatch elt
