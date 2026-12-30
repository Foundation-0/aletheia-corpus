namespace LetHide2
theorem t (n : Nat) : let P : Prop := ∀ m : Nat, m > 10 → m < 5 → m = m + 1; let Q : Prop := P; Q := by
  dsimp
  intro m h1 h2
  omega
end LetHide2
