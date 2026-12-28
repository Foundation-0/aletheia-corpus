from itertools import combinations,permutations
from collections import Counter
import json
doc=json.load(open('old.json'))
z=doc['H_Z'];x=doc['H_X']
f=[{q//127:q%127 for q in x[127*i]} for i in range(4)]
def cofactor(cols):
 a=set()
 for j in cols:
  for c in permutations(k for k in cols if k!=j):
   if all(t in r for t,r in zip(c,f)):
    a^={j*127-sum(r[t] for t,r in zip(c,f))%127+127*(sum(r[t] for t,r in zip(c,f))%127!=0)}
 return a
Z=list(map(set,z))
sups=[cofactor(cols) for cols in combinations(range(10),5)]
print(Counter(map(len,sups)),flush=True)
best=37
def test(a):
 global best
 if not a or len(a)>best+6:return
 if len(a)<best:
  best=len(a);print(best,sorted(a),flush=True)
 for b in Z:
  if len(a^b)<best:test(a^b)
for a in sups:test(a)
for a in sups:
 for b in Z:
  if len(a&b)>=3:test(a^b)
