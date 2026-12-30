import itertools,json
from collections import Counter
for n,s in [(132,'132-2-14'),(144,'144-18-10')]:
 C=json.load(open('results/codes/'+s+'.json')); L=json.load(open('inputs/logicals'+('132' if n==132 else '')+'.json'))
 for side,rows in enumerate([C['hx'],C['hz']]):
  count=Counter(pair for l in L[side] for pair in itertools.combinations(l,2))
  print(s,side,Counter(count[p] for row in rows for p in itertools.combinations(row,2)))
  for r in rows[::22 if n==132 else 8]:
   print(r,[(a,b) for a,b in itertools.combinations(r,2) if not count[a,b]])
