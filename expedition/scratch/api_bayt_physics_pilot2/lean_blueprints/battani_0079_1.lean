theorem battani_minute_per_degree :
    (∀ D : Nat, D * 59 + D = D * 60) ∧ 3915 * 59 + 3915 = 3915 * 60 := by
  constructor
  · intro D
    omega
  · decide

