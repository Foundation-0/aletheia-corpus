def sexa1 (a b : Nat) : Nat := a * 60 + b

theorem eccentric_bisect (e : Nat) : 2 * e - e = e - 0 := by omega

theorem iqtisas_jupiter_parameters :
    sexa1 2 45 * 4 = 11 * 60 ∧
    sexa1 2 45 * 240 = (60 * 60) * 11 ∧
    2 * sexa1 2 45 = sexa1 5 30 ∧
    sexa1 11 30 * 120 = (60 * 60) * 23 ∧
    sexa1 1 30 * 60 = sexa1 90 0 := by decide

