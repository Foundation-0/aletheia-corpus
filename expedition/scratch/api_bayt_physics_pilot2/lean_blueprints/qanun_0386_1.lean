/-- Sexagesimal degrees d;m,s,t encoded as an integer in units of 60^-3. -/
def sx3 (d m s t : Nat) : Nat := d * 216000 + m * 3600 + s * 60 + t

theorem qanun_vi6_mean_motion_excess :
    sx3 93 8 7 33 + sx3 91 10 10 22 = sx3 180 0 0 0 + sx3 4 18 17 55 ∧
    sx3 93 8 7 33 = sx3 91 10 10 22 + sx3 1 57 57 11 := by
  decide

