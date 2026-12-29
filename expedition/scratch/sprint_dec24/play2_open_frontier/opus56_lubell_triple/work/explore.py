import sys, itertools
from math import comb
from fractions import Fraction as Fr
def size(x): return bin(x).count('1')
def cmp(a,b): return a&b==a or a&b==b
def fams(n,ground):
    w={x:Fr(1,comb(n,size(x))) for x in ground}
    C={(a,b):cmp(a,b) for a in ground for b in ground}
    def grow(c,f,t):
        yield f,t
        for i,x in enumerate(c):
            rest=[y for y in c[i+1:] if all(C[a,x]+C[a,y]+C[x,y]!=1 for a in f)]
            yield from grow(rest,f+(x,),t+w[x])
    yield from grow(ground,(),Fr(0))
# lemma L: sizes in [2,n-2], contains some 2-set, misses some 2-set => weight <= 1-1/C(n,2)
for n in (4,5,6):
    g=[x for x in range(1,2**n-1) if 2<=size(x)<=n-2]
    pairs=set(x for x in g if size(x)==2)
    best=Fr(0);cnt=0; full1=0
    for f,t in fams(n,g):
        cnt+=1
        s=pairs.intersection(f)
        if s and s!=pairs and t>best: best=t
        if t==1: full1+=1
    print(n,cnt,best,1-Fr(1,comb(n,2)),'weight-one families',full1,flush=True)
