def stopped (L n : Nat) : Nat := L - L / n

theorem khwarizmi_ud_324 :
    stopped 324 2 = 162 ∧ stopped 324 3 = 216 ∧ stopped 324 4 = 243 ∧
    stopped 324 9 = 288 ∧ stopped 288 9 = 256 ∧ stopped 243 9 = 216 ∧
    324 * 1 = 162 * 2 ∧ 324 * 2 = 216 * 3 ∧ 324 * 3 = 243 * 4 ∧
    324 * 8 = 288 * 9 ∧ 288 * 8 = 256 * 9 ∧
    256 * 256 * 8 < 243 * 243 * 9 := by
  decide

