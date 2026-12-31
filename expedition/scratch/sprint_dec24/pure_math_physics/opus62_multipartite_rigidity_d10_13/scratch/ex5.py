import sys,random,time
from math import comb
from multiprocessing import Pool
from ex1 import D,P
from ex4 import *
def fast_def(d,t,seed,p=P):
    """nullity (row dependencies) of the Gale matrix mod p; first m vertices = coordinate basis"""
    rng=random.Random(repr((d,t,seed))); t=sorted(t,reverse=True)
    N=sum(t); m=N-d-1
    lab=[i for i,n in enumerate(t) for _ in range(n)]
    col={}
    for a in range(m):
        for b in range(a,m):
            if a==b or lab[a]!=lab[b]: col[(a,b)]=len(col)
    nc=len(col)
    X={v:[rng.randrange(1,p) for _ in range(m)] for v in range(m,N)}
    rows=[]
    for v in range(m,N):
        x=X[v]
        for u in range(v):
            if lab[u]!=lab[v]: continue
            r=[0]*nc
            if u<m:
                for b in range(m):
                    k=col.get((u,b) if u<=b else (b,u))
                    if k is not None: r[k]=x[b]
            else:
                y=X[u]
                for (a,b),k in col.items(): r[k]=(x[a]*y[a] if a==b else x[a]*y[b]+x[b]*y[a])%p
            rows.append(r)
    # eliminate
    rk=0; nr=len(rows)
    piv=[]
    for r in rows:
        for c,q in piv:
            v=r[c]
            if v: r=[(x-v*y)%p for x,y in zip(r,q)]
        c=next((i for i,x in enumerate(r) if x),None)
        if c is None: continue
        iv=pow(r[c],-1,p); piv.append((c,[x*iv%p for x in r])); rk+=1
    return nr-rk
def job(a):
    d,t=a; return d,t,fast_def(d,t,0)
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2])
    J=[]
    info={}
    for d in range(lo,hi+1):
        B,F=bases(d); a=b=0; L=[]
        for t in B:
            if merge_red(d,t): a+=1
            elif contr(d,t): b+=1
            else: L.append(t)
        info[d]=(len(F),sum(t[0]<=d for t in F),len(B),a,b,L); J+=[(d,t) for t in L]
    J.sort(key=lambda a:-sum(a[1]))
    bad={}
    with Pool(int(sys.argv[3])) as pool:
        for d,t,x in pool.imap_unordered(job,J):
            if x: bad.setdefault(d,[]).append((t,x))
    for d in info:
        i=info[d]; print(d,"viol",i[0],"n1<=d",i[1],"bases",i[2],"merge",i[3],"contr",i[4],"left",len(i[5]),i[5][:5],"BAD",bad.get(d),flush=True)
