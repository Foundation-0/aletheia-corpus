from pathlib import Path
D=Path('deliverable')
for f,line in [('pair',0),('triple',2)]:
 c='x'+open('mout').read().splitlines()[line].split()[-1]
 n=len(c)
 (D/(f+'.txt')).write_text(''.join(''.join(c[(j-i)%n] for j in range(n))+'\n' for i in range(n)))
for f in ['square','pair','triple']:
 h=(D/(f+'.txt')).read_text().replace('\n','')
 with open(f+'.inc','w') as file:
  for c in '012':file.write(f'def {f}{c} : Nat := {sum(1<<i for i,x in enumerate(h) if x==c)}\n')
