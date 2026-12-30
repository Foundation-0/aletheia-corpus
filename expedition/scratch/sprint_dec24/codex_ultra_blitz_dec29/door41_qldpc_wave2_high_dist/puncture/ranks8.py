from eight import *
from collections import Counter
for slug in '40-2-8 48-4-8 48-4-8-b 56-6-8 60-4-8 60-8-8-d 70-10-8 84-14-8-b 96-16-8-b 100-20-8-b 112-6-8 112-28-8 120-24-8-b'.split():
 x,z=load(slug)
 n,k=map(int,slug.split('-')[:2])
 goal7=pack(n-1,8,7)+1
 print(slug,'margin',k-goal7,flush=True)
 if k-goal7<1:continue
 for i,(a,b) in enumerate([(x,z),(z,x)]):
  logs=all8(a,b,n);base=basis(a)
  redlog=[(r,red(base,r)) for r in logs]
  ranks=[len(basis([v for r,v in redlog if r>>j&1])) for j in range(n)]
  print('XZ'[i],Counter(ranks),flush=True)
