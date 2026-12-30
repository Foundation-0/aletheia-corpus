namespace PropParamTrue
class NoVal (α : Type) : Prop where
  none : ∀ x : α, False
theorem t (α : Type) (P : Prop) (h : P) (x : α) : P := h
theorem t_satisfiable_witness : ∃ (α : Type) (P : Prop) (h : P) (x : α), True := ⟨Nat, True, trivial, 0, trivial⟩
end PropParamTrue
