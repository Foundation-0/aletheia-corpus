namespace ClassicalChooseHide
noncomputable def ex : ∃ f : Nat → Prop, ∀ m : Nat, f m = (m > 10 → m < 5 → m = m + 1) :=
  ⟨fun m => m > 10 → m < 5 → m = m + 1, by intro m; rfl⟩
noncomputable def pred (n : Nat) : Prop := (Classical.choose ex) n
theorem t (n : Nat) : pred n := by
  rw [show pred n = (n > 10 → n < 5 → n = n + 1) from Classical.choose_spec ex n]
  intro h1 h2
  omega
end ClassicalChooseHide
