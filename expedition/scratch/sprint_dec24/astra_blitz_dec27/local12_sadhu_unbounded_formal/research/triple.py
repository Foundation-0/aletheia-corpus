from itertools import permutations
from pathlib import Path
p=Path('deliverable/data')
A=[int(x) for x in (p/'quad.txt').read_text().split()]
B=[23,43,77,102,120,142,153,180,210,225,282,300,305,323,340,389,418,456,540,549,562,586,593,643,680,708,774,777,864,912]
allused=set(A+B)
rows=[[i for i in range(10) if x>>i&1] for x in A]
for P in permutations([1<<i for i in range(10)]):
 if not any(sum(P[i] for i in r) in allused for r in rows):
  C=[sum(P[i] for i in r) for r in rows]
  (p/'three.txt').write_text(' '.join(map(str,A+B+C))+'\n')
  break
