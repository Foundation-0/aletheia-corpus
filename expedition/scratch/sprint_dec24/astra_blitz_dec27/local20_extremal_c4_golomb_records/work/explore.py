from collections import Counter
from itertools import combinations
import glob
def read(g):
 b=g.strip()
 n= b[0]-63 if b[0]!=126 else (b[2]-63)*64+b[3]-63
 adj=[set() for i in range(n)]
 k=0
 b=b[1 if n<63 else 4:]
 for i in range(n):
  for j in range(i):
   if (b[k//6]-63)>>(5-k%6)&1:
    adj[i].add(j)
    adj[j].add(i)
   k+=1
 return adj
def examples(n):
 for f in sorted(glob.glob(f'iter*/n{n}.g6'),reverse=True):
  yield from open(f,'rb')
def weight(g):
 return sum((x-63).bit_count() for x in g.strip()[4:])
for n in (80,96,101,112,115,123,128,133,138,148,160,166,171,175,180,181,186,191,193,196,198,200,203):
 gs=list(examples(n))
 mx=max(map(weight,gs))
 gs=[g for g in gs if weight(g)==mx]
 a=read(gs[0]); deg=list(map(len,a))
 print(n,mx,len(gs),sorted(Counter(deg).items()),Counter(tuple(sorted((deg[i],deg[j]))) for i in range(n) for j in a[i] if i<j).most_common(7))
 print('  ',Counter(tuple(sorted(Counter(deg[y] for y in v).items())) for v in a).most_common(4))
