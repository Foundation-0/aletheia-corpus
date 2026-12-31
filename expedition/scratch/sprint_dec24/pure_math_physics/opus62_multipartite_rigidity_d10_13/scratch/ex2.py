import sys
from math import comb
from itertools import combinations
from ex1 import D,parts,formula
def surplus(d,t):
    N=sum(t); return comb(N,2)-sum(comb(n,2) for n in t)-d*N+comb(d+1,2)
def Pok(d,t):
    N=sum(t)
    for i in range(len(t)):
        for j in range(i):
            de=d-N+t[i]+t[j]
            if de>=2 and t[i]+t[j]<comb(de+2,2): return False
    return True
def split_best(d,t):
    """max over all whole bipartitions of F"""
    N=sum(t); S={0}
    for n in t: S|={x+n for x in S}
    return max([(a-d-1)*(N-a-d-1) for a in S if a>=d+2 and N-a>=d+2] or [0])
def Osub(d,t,size):
    N=sum(t);m=N-d-1;best=-10**9
    for T in combinations(range(len(t)),size):
        e=sum(D(t[i]+t[j]-m) for i,j in combinations(T,2))-sum(t[i] for i in T)
        if size==3: e-=D(sum(t[i] for i in T)-2*m)
        best=max(best,e)
    return best
def hered(d,t):
    """hereditary split excess F-s over subfamilies T"""
    N=sum(t);best=-10**9
    k=len(t)
    for r in range(2,k+1):
        for T in set(tuple(t[i] for i in c) for c in combinations(range(k),r)):
            de=d-(N-sum(T))
            if de<2: continue
            f=split_best(de,T)
            if f>0: best=max(best,f-surplus(de,T))
    return best
def exceptions(d):
    """all t (parts>=2), n1>=d+1, Maxwell, P ok, flexible by formula"""
    out=[]
    # contributing parts: D(n-p)>n
    for p in range(0,D(d+1)+1):
        q=p+d+1
        # need at least two contributors for P to pass
        g=0
        while D(g)<=p+g: g+=1
        nmin=p+g
        if 2*nmin>q: continue
        for r in parts(q,q,2):
            if len(r)<2 or r[1]<nmin: continue
            W=sum(max(0,D(n-p)-n) for n in r)
            top=max(D(n-p)-n for n in r)
            lo=max(d+1,r[0],top)
            for n1 in range(lo,W):
                t=(n1,)+r
                if surplus(d,t)>=0:
                    if not Pok(d,t): print("P?",d,t); continue
                    out.append(t)
    return out
if __name__=="__main__":
    a,b=int(sys.argv[1]),int(sys.argv[2])
    for d in range(a,b+1):
        ex=exceptions(d)
        ks={}
        for t in ex: ks[len(t)]=ks.get(len(t),0)+1
        O=[t for t in ex if Osub(d,t,3)<=0 and Osub(d,t,2)<=0]
        ns=[t for t in ex if split_best(d,t)<=surplus(d,t)]
        nh=[t for t in ex if hered(d,t)<=0]
        both=[t for t in O if t in set(ns)]
        both2=[t for t in O if t in set(nh)]
        print(d,"exc",len(ex),ks,"passO",len(O),O[:4],"passSplit",len(ns),ns[:4],"passHered",len(nh),nh[:4],"O+Split",len(both),both[:4],"O+hered",len(both2),both2[:4],flush=True)
