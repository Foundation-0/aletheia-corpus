import Init
theorem heavyEdge (a b p r u v w : Rat) (hb : 0 < b) (ha : b ≤ a)
    (hp : 0 ≤ p) (db : a*p = b*r) (hu : u ≤ 1) (hv : 0 ≤ v)
    (hw : 1/2 ≤ w) (hw' : w ≤ 1) :
    w*(p-r) + (1-w)*(u-v) ≠ 16101/30000 := by
  have h := Rat.mul_le_mul_of_nonneg_right ha hp
  have hr := Rat.le_of_mul_le_mul_left (db ▸ h : b*p ≤ b*r) hb
  have h₁ := Rat.mul_le_mul_of_nonneg_left (show p-r ≤ 0 by grind) (show 0 ≤ w by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (show u-v ≤ 1 by grind) (show 0 ≤ 1-w by grind)
  grind
#print axioms heavyEdge
