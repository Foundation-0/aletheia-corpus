namespace ClassicalChoiceHide
noncomputable def data : {f : Nat → Prop // ∀ n : Nat, f n = (n > 10 → n < 5 → n = n + 1)} :=
  Classical.choice (show Nonempty {f : Nat → Prop // ∀ n : Nat, f n = (n > 10 → n < 5 → n = n + 1)} from
    ⟨⟨fun n => n > 10 → n < 5 → n = n + 1, by intro n; rfl⟩⟩)
noncomputable def fn : Nat → Prop := data.val
theorem t (n : Nat) : fn n := by
  rw [show fn n = (n > 10 → n < 5 → n = n + 1) from data.property n]
  intro h1 h2
  omega
end ClassicalChoiceHide
