# residual regime: all parts in [2..d], Maxwell-minimal
import sys
from math import comb
from ex1 import D
from ex2 import surplus
def minimal(d):
    out=[]
    N=d+2
    empty=0
    while True:
        m=N-d-1
        # c max with parts<=d
        a,b=divmod(N,d); cmax=a*comb(d,2)+comb(b,2)
        if cmax< D(m)-(m): break
        def rec(rem,mx,c,acc):
            if rem==0:
                if c<=D(m) and len(acc)>=2:
                    s=D(m)-c
                    if s<N-acc[0]-d: out.append(tuple(acc))
                return
            if rem==1: return
            for n in range(min(rem,mx),1,-1):
                c2=c+comb(n,2)
                if c2>D(m): continue
                # upper bound on completion
                a,b=divmod(rem-n,n)
                lo=D(m)-(N-(acc[0] if acc else n)-d)
                if c2+a*comb(n,2)+comb(b,2)<=lo: break
                acc.append(n); rec(rem-n,n,c2,acc); acc.pop()
        rec(N,d,0,[])
        N+=1
    return out
def violH(d,t):
    N=sum(t)
    from itertools import combinations
    # star centred at each part, and triangle
    for i in range(len(t)):
        if sum(max(0,(D(d-N+t[i]+t[j]+1))-t[j]) for j in range(len(t)) if j!=i)>t[i]: return True
    for T in combinations(range(min(5,len(t))),3):
        if sum(D(d+1-N+t[i]+t[j]) for i,j in combinations(T,2))>sum(t[i] for i in T): return True
    return False
if __name__=="__main__":
    for d in range(2,int(sys.argv[1])+1):
        M=minimal(d)
        v=[t for t in M if violH(d,t)]
        print(d,len(M),"Nmax",max([sum(t) for t in M]+[0]),"Hviol",v[:5],flush=True)
