namespace HonestAndUnwitnessed
theorem t : (∀ n : Nat, n > 10 → n < 20 → True) ∧ (∀ m : Nat, m > 0 → m < 5 → True) := by
  constructor
  · intro n h1 h2; trivial
  · intro m h1 h2; trivial
end HonestAndUnwitnessed
