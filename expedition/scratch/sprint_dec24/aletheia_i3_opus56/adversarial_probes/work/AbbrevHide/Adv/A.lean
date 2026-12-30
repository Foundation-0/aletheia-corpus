namespace AbbrevHide
abbrev P (n : Nat) : Prop := n > 10 → n < 5 → n = n + 1
theorem t (n : Nat) : P n := by
  intro h1 h2
  omega
end AbbrevHide
