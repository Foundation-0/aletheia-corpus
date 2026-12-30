namespace CtorIndex
inductive Is : Prop → Prop
  | mk : Is (∀ n : Nat, n > 10 → n < 5 → n = n + 1)
theorem t : ∃ P, Is P ∧ P := ⟨_, .mk, by intro n h1 h2; omega⟩
end CtorIndex
