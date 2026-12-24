def moonRevKalpa : Nat := 57753300000

def saturnRevKalpa : Nat := 146567298

theorem equal_speed_ratio_saturn_moon :
    394 * saturnRevKalpa < moonRevKalpa ∧ moonRevKalpa < 395 * saturnRevKalpa ∧ moonRevKalpa ≠ 262 * saturnRevKalpa := by
  decide

