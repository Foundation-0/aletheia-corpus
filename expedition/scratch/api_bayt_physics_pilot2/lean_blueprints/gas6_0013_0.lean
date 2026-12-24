def circumference (deg : Nat) : Nat := 360 * deg

theorem circumference_scale (k d : Nat) : circumference (k * d) = k * circumference d := by
  unfold circumference
  exact Nat.mul_left_comm 360 k d

theorem mamun_degree_circumference :
    360 * 170 = 3 * 20400 ∧
    circumference 111815 = 40253400 ∧
    40253400 = 100 * 402534 ∧
    170 * 19732 < 3 * 1118150 ∧
    3 * 1118150 - 170 * 19732 = 10 ∧
    10 < 3 * 5 := by
  decide

