p='PackingGyroFab/Basic.lean'
s=open(p).read()
s=s.replace('''    · show (0 : Rat) = 0 + 0
      rfl''','''    · show (0 : Rat) = 0 + 0
      grind''')
s=s.replace('''theorem norm_eq_zero [Nonsquare d]''','''theorem sub_nonneg {x y : Quad d} : 0 ≤ y - x ↔ x ≤ y := by rw [zero_le, le_def]; rfl

theorem sub_pos {x y : Quad d} : 0 < y - x ↔ x < y := by
  show (_ ≤ _ ∧ ¬ _ ≤ _) ↔ (_ ≤ _ ∧ ¬ _ ≤ _)
  rw [sub_nonneg, le_def, le_def (x := y)]; simp only [re_sub, im_sub, re_zero, im_zero]
  rw [show 0 - (y.re - x.re) = x.re - y.re by grind, show 0 - (y.im - x.im) = x.im - y.im by grind]

theorem norm_eq_zero [Nonsquare d]''',1)
s=s.replace('''    have := mul_pos (x := z) (y := y - x) hz (by grind); grind''','''    rw [← sub_pos, show z * y - z * x = z * (y - x) by grind]; exact mul_pos hz (sub_pos.mpr h)''')
s=s.replace('''    have := mul_pos (x := y - x) (y := z) (by grind) hz; grind''','''    rw [← sub_pos, show y * z - x * z = (y - x) * z by grind]; exact mul_pos (sub_pos.mpr h) hz''')
a=s.index("theorem abs_mul [Nonsquare"); b=s.index("end Quad\n",a)
s=s[:a]+'''theorem abs_mul [Nonsquare d] (x y : Quad d) : abs (x * y) = abs x * abs y := by
  have h1 := mul_nonneg (abs_nonneg x) (abs_nonneg y)
  have h2 := abs_nonneg (x * y)
  have h3 : abs (x * y) * abs (x * y) = (abs x * abs y) * (abs x * abs y) := by
    have hx : abs x * abs x = x * x := by rcases abs_eq x with h | h <;> rw [h] <;> grind
    have hy : abs y * abs y = y * y := by rcases abs_eq y with h | h <;> rw [h] <;> grind
    have hz : abs (x * y) * abs (x * y) = x * y * (x * y) := by
      rcases abs_eq (x * y) with h | h <;> rw [h] <;> grind
    rw [hz, show abs x * abs y * (abs x * abs y) = (abs x * abs x) * (abs y * abs y) by grind, hx, hy]; grind
  have h4 : (abs (x * y) - abs x * abs y) * (abs (x * y) + abs x * abs y) = 0 := by grind
  rcases Classical.em (abs (x * y) - abs x * abs y = 0) with h | h
  · grind
  · rcases Classical.em (abs (x * y) + abs x * abs y = 0) with h' | h'
    · grind
    · exact absurd h4 (mul_ne_zero h h')

theorem abs_of_nonneg {x : Quad d} (h : 0 ≤ x) : abs x = x := if_pos h

'''+s[b:]
open(p,'w').write(s)
