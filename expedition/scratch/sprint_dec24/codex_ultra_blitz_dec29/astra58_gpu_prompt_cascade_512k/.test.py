from bank55 import *
s=english()
for a,rows in banks_to_check():
 h=overlaps(vocabulary(rows),set.union(*CUES.values()),s)
 if any(h):print(a,h)
for a,b in itertools.permutations(PARTS,2):
 print(a,b,overlaps(vocabulary(forms(a)),CUES[b],s))
print(NEW)
