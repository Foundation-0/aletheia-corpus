namespace IfHide
theorem t (n : Nat) : (if h1 : n > 10 then (if h2 : n < 5 then n = n + 1 else True) else True) := by
  split
  · split
    · omega
    · trivial
  · trivial
end IfHide
