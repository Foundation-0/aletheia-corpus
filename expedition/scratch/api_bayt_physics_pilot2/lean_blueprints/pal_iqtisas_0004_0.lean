/-- Sexagesimal 6;20 in units of 1/60. -/
def sixTwenty : Nat := 6 * 60 + 20

theorem sixTwenty_eq : sixTwenty = 380 := rfl

/-- 60 : 6;20 as 3600 : 380 (both in units of 1/60) equals 180 : 19 for any common multiple k. -/
theorem ratio_scale (k : Nat) : (3600 * k) * 19 = 180 * (380 * k) := by
  omega

/-- Kitab al-Iqtisas: eccentric radius : epicycle radius = 60 : 6 1/3 = 180 : 19. -/
theorem iqtisas_lunar_radius_ratio :
    sixTwenty * 3 = 19 * 60 ∧ (60 * 60) * 19 = 180 * sixTwenty := by
  decide

