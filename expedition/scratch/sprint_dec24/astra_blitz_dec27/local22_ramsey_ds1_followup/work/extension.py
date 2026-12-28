from itertools import combinations, product
from collections import Counter
a=open('f1').read().split()
V=range(36)
t='AAAAAABBBCCCCCCDDDEEEFFFGGGHHHIIIACD'
groups=[{i for i in V if t[i]==x} for x in 'ABCDEFGHI']
tri=[q for q in combinations(range(9),3) if all(a[t.index(chr(65+i))][t.index(chr(65+j))]=='3' for i,j in combinations(q,2))]
print(tri,len(tri))
def independent(S,c):
 m=[{i for i in S if a[v][i]==c} for v in V]
 def rec(t,mask):
  yield t
  for i in mask:
   yield from rec(t+[i],[j for j in mask if j>i and not m[i]&m[j]])
 return rec([],sorted(S))
sets=[list(independent(V,k)) for k in '012']
print(Counter(map(len,sets[0])))
avoid=[{i for i in range(9) if m>>i&1} for m in range(512) if all(any(m>>i&1 for i in q) for q in tri)]
def rem(D):
 return set.union(*(groups[j] for j in D))
for D in sorted(avoid,key=lambda D:len(rem(D))):
 if any(D-{j} in avoid for j in D):continue
 s=rem(D)
 r=[max(len(s.intersection(u)) for u in T) for T in sets]
 print(''.join(chr(65+i) for i in sorted(D)),len(s),r)
