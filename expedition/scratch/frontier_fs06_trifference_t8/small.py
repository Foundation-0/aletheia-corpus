from itertools import combinations,product
from random import Random
V=list(product(range(3),repeat=3))
P=[v for v in V if v!=(0,0,0) and next(x for x in v if x)==1]
for X in combinations(P,9):
 C=[''.join(str(sum(a*b for a,b in zip(x,v))%3) for x in X) for v in V]
 if all(any(len(set(z))==3 for z in zip(*t)) for t in combinations(C,3)):
    print(X,C);break
R=Random(405)
for n,l in [(1,[0,1,2]),(2,[0,1,5,8]),(3,[0,4,11,16,23,24]),(4,[0,13,26,34,38,48,59,69,73]),(5,[27,80,107,115,119,129,175,221,231,235]),(6,[0,121,242,319,349,359,443,471,530,618,640,662,706])]:
 W=[''.join(w) for w in product('012',repeat=n)]
 C=[W[x] for x in l]
 print(C,all(any(len(set(z))==3 for z in zip(*t)) for t in combinations(C,3)))
for _ in range(200000):
 B=[[R.randrange(3) for _ in range(8)] for _ in range(7)]
 C=[''.join(str((i+j)%3) for i in w) for w in B for j in range(3)]
 if all(sum(1<<sum(a==b for a,b in zip(x,y)) for y in C if x!=y)<=256 for x in C) and len(set(C))==21 and all(sum(a!=b for a,b in zip(x,y))>=4 for x,y in combinations(C,2)):
    print(C[::3]);break
