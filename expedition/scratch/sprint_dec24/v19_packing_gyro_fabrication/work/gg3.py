p='PackingGyroFab/Basic.lean'
s=open(p).read()
s=s.replace('''theorem mul_eq_zero {a b : Rat}''','''theorem div_le_iff {a b c : Rat} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  rw [← Std.not_lt, ← Std.not_lt, Rat.lt_div_iff hb]

theorem le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  rw [← Std.not_lt, ← Std.not_lt, Rat.div_lt_iff hc]

theorem mul_eq_zero {a b : Rat}''',1)
open(p,'w').write(s)
p='PackingGyroFab/GoldenGaps.lean'
s=open(p).read()
s=s.replace("Rat.div_le_iff","div_le_iff").replace("Rat.le_div_iff","le_div_iff").replace("if_pos","ite_eq_left").replace("if_neg","ite_eq_right")
s=s.replace("theorem Golden.le_one","omit [DecidableLT K] in\ntheorem Golden.le_one",1)
s=s.replace('''        have := fibN_pos (n + 1)
        exact ⟨n + 1, by show fibN (n + 3) < N + 1; omega, by omega⟩''','''        have h5 : 0 < fibN (n + 2) := fibN_pos (n + 1)
        exact ⟨n + 1, by show fibN (n + 3) < N + 1; omega, by rw [e]; omega⟩''')
s=s.replace('''⟨⟨by grind, Rat.div_lt_iff h0 |>.mpr (by grind)⟩, fun k h2 h3''','''⟨⟨le_div_iff h0 |>.mpr (by grind), Rat.div_lt_iff h0 |>.mpr (by grind)⟩, fun k h2 h3''')
s=s.replace('''    have e : (q : Rat) * ((p : Rat) / q) = p := by grind
    rw [e, ← Rat.intCast_natCast, ← Rat.intCast_sub] at hm
    rw [hm] at hr ⊢''','''    have e : (q : Rat) * ((p : Rat) / q) - m = ((p : Int) - m : Int) := by
      rw [Rat.intCast_sub, Rat.intCast_natCast]; grind
    rw [e] at hm
    rw [hm] at hr ⊢''')
s=s.replace('''  · rw [hz]; decide +kernel
  · have := spot_range hs.1 hs.2 j
    simp only [spot, ahead]; grind''','''  · rw [hz]; simp only [spot, ahead]; grind
  · have := spot_range hs.1 hs.2 j
    simp only [spot, ahead]; grind''')
open(p,'w').write(s)
