def mamunDegreeThirds : Nat := 56 * 3 + 2

theorem circumference_thirds (a b : Nat) : 360 * (3 * a + b) = 3 * (360 * a + 120 * b) := by
  omega

theorem mamun_degree_circumference :
    mamunDegreeThirds = 170 ∧ 360 * mamunDegreeThirds = 3 * 20400 ∧
    20400 * 4000 = 81600000 ∧ 81600000 * 24 = 1958400000 ∧ 24 * 850 = 20400 := by
  decide
