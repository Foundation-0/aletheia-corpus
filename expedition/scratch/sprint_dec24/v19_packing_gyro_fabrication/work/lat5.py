p='PackingGyroFab/Lattice.lean'
s=open(p).read()
s=s.replace('''      · rw [ite_eq_right e, ← sum_zero (R := Rat) (n := n)]
        exact sum_congr fun k => by rw [ite_eq_right e]; exact Rat.zero_mul _
''','''      · rw [ite_eq_right e]
        exact (sum_congr fun k => by rw [ite_eq_right e]; exact Rat.zero_mul _).trans sum_zero
''')
open(p,'w').write(s)
