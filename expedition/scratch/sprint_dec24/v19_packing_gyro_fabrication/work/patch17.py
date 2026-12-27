p='PackingGyroFab/Rotation.lean'
s=open(p).read()
s=s.replace('''  [DecidableLT K] [DecidableLE K]
''','''  [DecidableLT K]
''')
s=s.replace('''/-- Way from `x` to `y`''','''variable [DecidableLE K]

/-- Way from `x` to `y`''')
s=s.replace('''/-- For distinct points the closest steps''','''omit [DecidableLE K] in
/-- For distinct points the closest steps''')
a=s.index("theorem spot_turns"); b=s.index("/-- Positions add up")
s=s[:a]+s[b:]
s=s.replace('''  have := spot_add h0 h1 i k
  unfold ahead; grind

theorem ahead_earlier''','''  unfold ahead
  rcases spot_add h0 h1 i k with h | h <;> rw [h] <;> split <;> grind

theorem ahead_earlier''')
s=s.replace('''  have := spot_add h0 h1 i k
  unfold ahead; grind
''','''  unfold ahead
  rcases spot_add h0 h1 i k with h | h <;> rw [h] <;> split <;> grind
''')
open(p,'w').write(s)
