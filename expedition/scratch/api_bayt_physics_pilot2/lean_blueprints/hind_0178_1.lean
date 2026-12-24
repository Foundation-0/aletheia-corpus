def piLoNum : Nat := 314159

def piHiNum : Nat := 314160

def piDen : Nat := 100000

theorem pulisa_radius_rounds_to_3438 :
    6875 * piHiNum ≤ 21600 * piDen ∧ 21600 * piDen < 6877 * piLoNum := by
  decide

