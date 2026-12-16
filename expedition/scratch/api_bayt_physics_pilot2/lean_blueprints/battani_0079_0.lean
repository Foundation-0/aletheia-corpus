def scaleOK (a b : Nat) : Bool :=
  Nat.ble (a * 59) (b * 60 + 30) && Nat.ble (b * 60) (a * 59 + 30)

theorem battani_lunar_limits :
    scaleOK 315 310 = true ∧ scaleOK 630 620 = true ∧ scaleOK 2362 2323 = true ∧
    scaleOK 3915 3850 = true ∧ scaleOK 3285 3230 = true ∧
    3540 + 310 = 3850 ∧ 3540 - 310 = 3230 ∧
    2323 + 310 = 2633 ∧ 2323 - 310 = 2013 := by
  decide

