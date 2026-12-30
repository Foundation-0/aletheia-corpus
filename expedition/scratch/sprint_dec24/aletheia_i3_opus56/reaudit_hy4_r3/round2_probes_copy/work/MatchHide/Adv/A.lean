namespace MatchHide
theorem t (n : Nat) : match n with
  | 0 => (1 : Nat) = 1
  | k + 1 => (∀ m : Nat, m > 10 → m < 5 → m = m + 1) := by
  cases n with
  | zero => rfl
  | succ k => intro m h1 h2; omega
end MatchHide
