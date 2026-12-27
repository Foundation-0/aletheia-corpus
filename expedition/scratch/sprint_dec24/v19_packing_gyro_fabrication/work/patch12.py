p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace('''    refine ⟨_, _, ?_, ?_⟩
    · exact (pell (2 * (m + 1))).1
    · exact (pell (2 * (m + 1))).2
''','''    refine ⟨(pell (2 * (m + 1))).1, (pell (2 * (m + 1))).2, ?_, ?_⟩
''')
s=s.replace('''  generalize Quad.abs (err golden p q) = e at *
''','''  generalize Quad.abs (err golden p q) = e at *
  generalize (q : Quad 5) = q at *
''',1) if "generalize (q : Quad 5) = q at *" not in s else s
s=s.replace("  rcases Classical.em (2 - golden ≤ (q : Quad 5) * e) with h | h","  generalize (q : Quad 5) = q at *\n  rcases Classical.em (2 - golden ≤ q * e) with h | h") if "generalize (q : Quad 5) = q at *" not in s else s
open(p,'w').write(s)
