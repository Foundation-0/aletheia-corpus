import importlib.util, itertools, sys
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location("ck","mechanism_consensus_cert_checker.py");CK=importlib.util.module_from_spec(sp);sp.loader.exec_module(CK)
def simplex(A,b,c):
    """min c x, A x=b, x>=0 exact two-phase, Bland"""
    m,n=len(A),len(A[0])
    T=[]
    for i in range(m):
        r=[F(v) for v in A[i]]; bi=F(b[i])
        if bi<0: r=[-v for v in r];bi=-bi
        T.append(r+[F(int(i==j)) for j in range(m)]+[bi])
    basis=[n+i for i in range(m)]
    def solve(cost,allowed):
        while True:
            y=[cost[basis[i]] for i in range(m)]
            enter=None
            for j in range(allowed):
                if j in basis: continue
                rc=cost[j]-sum(y[i]*T[i][j] for i in range(m) if T[i][j])
                if rc<0: enter=j;break
            if enter is None: return
            best=None
            for i in range(m):
                if T[i][enter]>0:
                    q=T[i][-1]/T[i][enter]
                    if best is None or q<best[0] or (q==best[0] and basis[i]<basis[best[1]]): best=(q,i)
            if best is None: raise RuntimeError("unbounded")
            i=best[1];pv=T[i][enter];T[i]=[v/pv for v in T[i]]
            for k in range(m):
                if k!=i and T[k][enter]:
                    f=T[k][enter];T[k]=[a-f*d for a,d in zip(T[k],T[i])]
            basis[i]=enter
    solve([F(0)]*n+[F(1)]*m,n+m)
    if sum(T[i][-1] for i in range(m) if basis[i]>=n)!=0: return None
    solve([F(v) for v in c]+[F(10**6)]*m,n)
    x=[F(0)]*n
    for i in range(m):
        if basis[i]<n: x[basis[i]]=T[i][-1]
    return x
def farkas(first,second,ir=True):
    p,q,k=len(first),len(second),len(first[0])
    pick=[]
    for u in first:
        r=[]
        for v in second:
            w=[a+b for a,b in zip(u,v)];z=w.index(max(w))
            if w.count(max(w))>1: return "tie"
            r.append(z)
        pick.append(r)
    steps=[("first",(x,z,y)) for x in range(p) for z in range(p) if z!=x for y in range(q)]+[("second",(x,y,z)) for x in range(p) for y in range(q) for z in range(q) if z!=y]
    if ir: steps+=[(s,(x,y)) for s in("firstIn","secondIn") for x in range(p) for y in range(q)]
    c=[];cols=[]
    for s,a in steps:
        k0,t=CK.condition({"first":first,"second":second,"pick":pick},s,a)
        c.append(k0);col=[0]*(p*q)
        for (x,y),g in t: col[x*q+y]+=g
        cols.append(col)
    A=[[col[i] for col in cols] for i in range(p*q)]+[[1]*len(cols)]
    x=simplex(A,[0]*(p*q)+[1],c)
    val=sum(a*b for a,b in zip(x,c))
    return pick,val,[(w,s,a) for w,(s,a) in zip(x,steps) if w]
if __name__=="__main__":
    fr=lambda rows:[[F(v) for v in r] for r in rows]
    tests={
     "auction 1,3 / 2,4":(fr([[1,0],[3,0]]),fr([[0,2],[0,4]])),
     "auction 0,3/1,2":(fr([[0,0],[3,0]]),fr([[0,1],[0,2]])),
     "auction 0,2,4 / 1,3":(fr([[0,0],[2,0],[4,0]]),fr([[0,1],[0,3]])),
     "auction 0,2,4 / 1,3,5":(fr([[0,0],[2,0],[4,0]]),fr([[0,1],[0,3],[0,5]])),
     "trade 1,3/0,2":(fr([[0,1],[0,3]]),fr([[0,0],[0,-2]])),
     "project":(fr([[1,0],[1,3]]),fr([[1,0],[1,3]])),
     "project2":(fr([[1,0],[0,2]]),fr([[2,0],[0,3]])),
    }
    for n,(a,b) in tests.items():
        for ir in (True,False): print(n,ir,farkas(a,b,ir))
