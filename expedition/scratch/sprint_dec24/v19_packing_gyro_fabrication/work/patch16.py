p='PackingGyroFab/Golden.lean'
s=open(p).read()
s=s.replace('''        · rfl
        · show (0 : Rat) = 0 - (5 * 0 + 0 * (c * c)); grind]; rfl''','''        · show (1 : Rat) - 5 * (c * c) = 1 - (5 * (c * c) + (5 : Nat) * (0 * 0)); grind
        · show (0 : Rat) = 0 - (5 * 0 + 0 * (c * c)); grind]; rfl''')
open(p,'w').write(s)
