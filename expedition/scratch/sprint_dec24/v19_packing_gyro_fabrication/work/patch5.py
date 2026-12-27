p='PackingGyroFab/Basic.lean'
s=open(p).read()
a=s.index("theorem sub_pos {x y"); b=s.index("theorem norm_eq_zero [Nonsquare d]")
s=s[:a]+'''theorem sub_pos {x y : Quad d} : 0 < y - x ↔ x < y := by
  have h : y - x ≤ 0 ↔ y ≤ x := by
    rw [le_def, le_def]; simp only [re_sub, im_sub, re_zero, im_zero]
    rw [show 0 - (y.re - x.re) = x.re - y.re by grind, show 0 - (y.im - x.im) = x.im - y.im by grind]
  show (_ ≤ _ ∧ ¬ _ ≤ _) ↔ (_ ≤ _ ∧ ¬ _ ≤ _)
  rw [sub_nonneg, h]

'''+s[b:]
s=s.replace("abs x = x := if_pos h","abs x = x := ite_eq_left h")
open(p,'w').write(s)
