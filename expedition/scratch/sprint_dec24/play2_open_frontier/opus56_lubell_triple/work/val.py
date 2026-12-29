# exact check of max total weight for k disjoint legal families, small n, via subset DP over maximal legal families (n=4), bounds for n=5
from math import comb
from fractions import Fraction as Fr
import sys; sys.setrecursionlimit(10000)
def size(x): return bin(x).count('1')
def cmp(a,b): return a&b==a or a&b==b
def fams(n):
    g=list(range(1,2**n-1)); w={x:60//comb(n,size(x)) for x in g}
    C={(a,b):cmp(a,b) for a in g for b in g}
    def grow(c,f,t):
        yield f,t
        for i,x in enumerate(c):
            rest=[y for y in c[i+1:] if all(C[a,x]+C[a,y]+C[x,y]!=1 for a in f)]
            yield from grow(rest,f|1<<x,t+w[x]) if False else grow2(rest,f+(x,),t+w[x])
    grow2=grow
    yield from grow(g,(),0)
def run(n,kmax):
    L=[(sum(1<<x for x in f),t) for f,t in fams(n)]
    print(n,len(L))
    L.sort(key=lambda p:-p[1])
    W=dict(L); top=L[0][1]
    # branch and bound: families in non-increasing weight, pairwise disjoint
    for k in range(1,kmax+1):
        best=[0]
        def go(cands,left,tot):
            if left==0:
                best[0]=max(best[0],tot); return
            for i,(m,t) in enumerate(cands):
                if tot+left*t<=best[0]: return
                best[0]=max(best[0],tot+t)
                if left==1: return
                lim=(best[0]-tot-t)//(left-1)
                go([p for p in cands[i+1:] if not p[0]&m],left-1,tot+t)
        go(L,k,0)
        print(n,k,Fr(best[0],60),flush=True)
run(4,3); run(5,4)
