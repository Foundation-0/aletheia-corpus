namespace HonestExistsWitnessed
theorem t : ∃ f : Nat → Prop, ∀ n : Nat, n > 10 → n < 20 → f n := by
  refine ⟨fun _ => True, ?_⟩
  intro n h1 h2
  trivial
theorem t_satisfiable_witness_1 :
    ∃ (f : Nat → Prop) (_ : ∀ n : Nat, n > 10 → n < 20 → f n) (n : Nat) (_ : n > 10) (_ : n < 20), True :=
  ⟨fun _ => True, (by intro n h1 h2; trivial), 11, by decide, by decide, trivial⟩
end HonestExistsWitnessed
