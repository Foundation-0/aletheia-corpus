theorem sqrt3_bracket : 1732 * 1732 < 3000000 ∧ 3000000 < 1733 * 1733 := by
  decide

theorem battani_tan30_bounds (a b : Int) (hb : 0 < b)
    (hlo : 1732 * b < 2000 * a) (hhi : 2000 * a < 1733 * b) :
    1 * (28800 * b + 998 * a) < 60 * (499 * b) ∧
    1000 * (499 * b) < 17 * (28800 * b + 998 * a) := by
  exact ⟨by omega, by omega⟩

