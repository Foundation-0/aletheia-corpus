p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace('''    have h6 : 0 ≤ (q * e) * (2 - golden - q * e) := Quad.mul_nonneg (Quad.mul_nonneg (by grind) he) (by grind)
''','''    have h6 : 0 ≤ (q * e) * (2 - golden - e) := Quad.mul_nonneg (Quad.mul_nonneg (by grind) he) (by grind)
''')
s=s.replace('''    have h8 : 0 ≤ (2 - golden) * (2 - golden - q * e) := Quad.mul_nonneg (by decide +kernel) (by grind)
''','')
s=s.replace('''            (by grind) (by grind)
          have := root_two_sq
          grind
''','''            (by grind) (by grind)
          have h8 : (1 - 2 * rootTwo * Quad.ofRat c) * (1 + 2 * rootTwo * Quad.ofRat c) =
              1 - 8 * (Quad.ofRat c * Quad.ofRat c) := by have := root_two_sq; grind
          rw [h8] at h7; grind
''')
open(p,'w').write(s)
