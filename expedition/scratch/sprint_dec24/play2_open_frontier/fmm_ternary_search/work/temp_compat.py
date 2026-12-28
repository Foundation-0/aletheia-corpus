"""Prune dual directions using orthogonality and the middle matrices."""
from pathlib import Path
import runpy
import json
from itertools import product
from math import gcd
globals().update({k:v for k,v in runpy.run_path(str(Path(__file__).with_name("columns.py"))).items() if k in ('dot','binary_rank','feasible')})
d=json.loads(Path('schemes/z277_shear.json').read_text())
n=7
vs=[[v[i:i+n] for i in range(0,n*n,n)] for v in d['V']]
X=[]
Y=[]
for a in vs:
    i,j=next((i,j) for i,j in product(range(n),repeat=2) if a[i][j])
    if all(a[i][j]*a[k][l]==a[k][j]*a[i][l] for k,l in product(range(n),repeat=2)):
        c=[r[j] for r in a]
        X.append(tuple(x//gcd(*c) for x in c))
        Y.append(tuple(x//gcd(*a[i]) for x in a[i]))
def supported(v,rows):
    return binary_rank([x for x in rows if not dot(x,v)])>=6 and any(abs(dot(x,v))==1 for x in rows)
q=feasible([u[i:i+n]for u in d['U']for i in (0,n)],n)
r=feasible([w[i::2]for w in d['W']for i in (0,1)],n)
h=feasible(X,n)
c=feasible(Y,n)
print('initial',*map(len,(q,r,h,c)),flush=True)
def prune(h,q,c,r):
    h=[x for x in h if supported(x,q)]
    q=[x for x in q if supported(x,h)]
    c=[x for x in c if supported(x,r)]
    r=[x for x in r if supported(x,c)]
    return h,q,c,r
# skip
print('dual',*map(len,(q,r,h,c)),flush=True)
graph={}
for x in h:
    tests=[tuple(dot(x,col) for col in zip(*v)) for v in vs]
    graph[x]=set(y for y in c if all(abs(dot(t,y))<=1 for t in tests))
for rnd in range(10):
    h=[x for x in h if binary_rank(graph[x].intersection(c))==7]
    print("H",len(h),binary_rank(h))
    c=[y for y in c if binary_rank([x for x in h if y in graph[x]])==7]
    # skip
    print('round',rnd,*map(len,(q,r,h,c)),flush=True)
    if not h:break
