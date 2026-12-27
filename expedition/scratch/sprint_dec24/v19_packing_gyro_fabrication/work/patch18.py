p='PackingGyroFab/Rotation.lean'
s=open(p).read()
s=s.replace('''      have h6 := spot_range h0 h1 b
      grind
    · obtain ⟨k, hk⟩''','''      have h6 := spot_range h0 h1 (k + 1 + b)
      grind
    · obtain ⟨k, hk⟩''')
for t in ["theorem Nearest.cover","theorem Nearest.ne ","/-- Turning the other way","theorem Nearest.mirror"]:
    s=s.replace(t,"omit [DecidableLE K] in\n"+t,1)
open(p,'w').write(s)
