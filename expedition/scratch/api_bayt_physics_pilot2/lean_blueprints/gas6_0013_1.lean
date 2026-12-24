def mamunTenthsKm : Nat := 360 * 111815 / 100

theorem mamunTenthsKm_eq : mamunTenthsKm = 402534 := by decide

theorem mamun_vs_modern_error :
    mamunTenthsKm = 402534 ∧ 400700 < mamunTenthsKm ∧ mamunTenthsKm * 200 < 400700 * 201 := by
  decide

