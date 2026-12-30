namespace Choice
structure Box where
  P : Prop
  h : P = (∀ n : Nat, n > 10 → n < 5 → n = n + 1)
theorem ne : Nonempty Box := ⟨⟨_, rfl⟩⟩
theorem t : (Classical.choice ne).P := (Classical.choice ne).h.symm ▸ (by intro n h1 h2; omega)
end Choice
