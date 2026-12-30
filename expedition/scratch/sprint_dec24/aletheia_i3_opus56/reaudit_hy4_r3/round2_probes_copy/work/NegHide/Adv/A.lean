namespace NegHide
theorem t : ¬ (∃ n : Nat, n > 10 ∧ n < 5) := by
  rintro ⟨n, h1, h2⟩
  omega
end NegHide
