namespace HonestExistsUnwitnessed
theorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 20 → f n := by
  refine ⟨fun _ => True, ?_⟩
  intro n h1 h2
  trivial
end HonestExistsUnwitnessed
