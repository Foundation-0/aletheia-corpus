p='PackingGyroFab/Lattice.lean'
s=open(p).read()
s=s.replace('''      · simp only [e, ite_false]
        rw [← sum_zero (R := Rat) (n := n)]; exact sum_congr fun k => by grind
''','''      · rw [ite_eq_right e, ← sum_zero (R := Rat) (n := n)]
        exact sum_congr fun k => by rw [ite_eq_right e]; grind
''')
s=s.replace('''      have := h (x + t * y) y (by rcases Classical.em (y = 0) with e | e <;> [(left; subst e; grind); exact Or.inr e])
''','''      have := h (x + t * y) y (by
        rcases Classical.em (y = 0) with e | e
        · subst e; rw [Int.mul_zero, Int.add_zero]; exact hxy
        · exact Or.inr e)
''')
open(p,'w').write(s)
