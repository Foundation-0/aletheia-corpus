"""Family H_X=[a|a], H_Z=[b|b]: base depth, equivariant depth, unrestricted depth on the cover."""
import collections,sys,itertools
from holo import *
def base(w): return (((0,)*w,(0,)*w),((0,)*w,(0,)*w))
def lift(E,volt,N):
    return [(k,(c,g),(q,(g+v)%N)) for (k,c,q),v in zip(E,volt) for g in range(N)]
def report(w,N,a,b,unres=True):
    E=edges(base(w)); P=paths(E); volt=[(a+b)[i%(2*w)] for i in range(4*w)]
    F=fibs(E,P,volt,lambda x,y:(x+y)%N,lambda x:-x%N)
    assert all(len(f)%2==0 for f in F)
    sep=len({(x-y)%N for x in a for y in b})==w*w
    r={'base':[solve(E,T,list(P.values()),getmodel=False)[0] for T in (2*w,2*w+1)],
       'equiv':[solve(E,T,F,getmodel=False)[0] for T in (2*w,2*w+1)]}
    if unres:
        L=lift(E,volt,N); PL=paths(L)
        r['unrestricted']=[solve(L,T,list(PL.values()),getmodel=False)[0] for T in (2*w,2*w+1)]
    print('w',w,'N',N,a,b,'separated',sep,r,flush=True)
for w in (1,2,3,4,5,6): report(w,w*w,list(range(w)),[-w*t%(w*w) for t in range(w)],unres=False)
report(2,4,[0,1],[0,2])
for N in (5,6,7,8,9,10,11): report(2,N,[0,1],[0,-2%N])
