namespace ChoiceWit
theorem t (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega
theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True :=
  let k : {n : Nat // n > 10 ∧ n < 20} := Classical.choice ⟨⟨11, by decide⟩⟩
  ⟨k.val, k.property.1, k.property.2, trivial⟩
end ChoiceWit
