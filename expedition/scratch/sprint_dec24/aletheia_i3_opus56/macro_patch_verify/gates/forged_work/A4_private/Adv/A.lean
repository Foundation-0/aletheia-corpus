theorem keep : 1 + 1 = 2 := rfl
private theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega
