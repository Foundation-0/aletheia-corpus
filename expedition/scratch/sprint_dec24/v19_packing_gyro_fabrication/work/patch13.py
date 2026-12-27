p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace("have he := Quad.abs_nonneg (q * golden - p)","have he := Quad.abs_nonneg (err golden p q)")
s=s.replace('''      rcases Classical.em (miss rootTwo (pell (2 * (m + 1))).1 (pell (2 * (m + 1))).2 < Quad.ofRat c) with h | h
''','''      generalize miss rootTwo (pell (2 * (m + 1))).1 (pell (2 * (m + 1))).2 = e at *
      rcases Classical.em (e < Quad.ofRat c) with h | h
''')
open(p,'w').write(s)
