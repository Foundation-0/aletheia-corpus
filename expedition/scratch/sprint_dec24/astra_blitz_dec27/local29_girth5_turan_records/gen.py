from itertools import combinations
import collections
for n in [10,11]:
 fs={int(m):[tuple(map(int,x.split('-'))) for x in y] for m,c,*y in map(str.split,open('f'+str(n)))}
 for m,E in fs.items():
  if m>15 or len(E)+len(fs.get(31-m,[]))< (27 if n==10 else 31):continue
  for b in [m,31-m]:
   best=[]
   for k in range(n+1):
    best.append(max(sum(i in S and j in S for i,j in fs[b]) for S in combinations(range(n),k)))
   print(n,b,sorted(collections.Counter(i for e in fs[b] for i in e).values()),best)
