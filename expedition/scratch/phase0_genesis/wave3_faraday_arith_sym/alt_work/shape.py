from itertools import permutations
from collections import Counter
def canon(g):
 r=tuple(int(c,16) for c in g)
 def perm(p):
  u=tuple(sum((1<<l) for l,k in enumerate(p) if r[i+j]>>k&1) for j in (0,4) for i in p)
  return min(u,u[4:]+u[:4])
 return min(perm(p) for p in permutations(range(4)))
shapes={}
for line in open("grlog"):
 if ',' not in line or ':' in line:continue
 a,t,x,y,g=line.split();shapes.setdefault((t,x==y,canon(g)),[]).append(line.strip())
for k,v in shapes.items(): print(*k, len(v), v[0])
