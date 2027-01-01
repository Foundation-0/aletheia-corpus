from collections import defaultdict
from itertools import combinations
F=[tuple(map(int,l.split())) for l in open('96.in').readlines()[1:]]
for t in range(3):
 d=defaultdict(list)
 for i,x in enumerate(F):d[x[t]].append(i)
 print(t,[v for v in d.values() if len(v)>1])
 X=set()
 for i,x in enumerate(F):
  for j,y in enumerate(F[:i]):
   for k in d[x[t]^y[t]]:
    if k<j:X.add((k,j,i))
 print(sorted(X))
