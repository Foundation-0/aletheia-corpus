namespace ExistsHide
theorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 5 → f n := by
  refine ⟨fun _ => False, ?_⟩
  intro n h1 h2; omega
end ExistsHide
