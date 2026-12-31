import sys,random,time
from math import comb
from functools import lru_cache
from ex1 import D,parts,rank_mod,P
from ex3 import minimal
def star_ok(d,t):
    N=sum(t); m=N-d-1
    for i in set(t):
        W=0; skip=False
        for j in t:
            if j==i and not skip: skip=True; continue
            w=D(i+j-m)-j
            if w>0: W+=w
        if W>i: return False
    return True
def tri_ok(d,t):
    N=sum(t); m=N-d-1; k=len(t)
    for a in range(k):
        for b in range(a+1,k):
            if t[a]+t[b]<=m: break
            for c in range(b+1,k):
                if t[b]+t[c]<=m: break
                T=t[a]+t[b]+t[c]
                if D(t[a]+t[b]-m)+D(t[a]+t[c]-m)+D(t[b]+t[c]-m)-D(T-2*m)>T: return False
    return True
@lru_cache(None)
def phi(d,t):
    """predicted rigidity; t any multiset"""
    t=tuple(sorted(t,reverse=True)); N=sum(t)
    if N<=d+1: return all(n==1 for n in t)
    if d==1: return len(t)>=2
    if t[-1]==1: return phi(d-1,t[:-1])
    m=N-d-1
    if t[0]>m: return False
    if sum(comb(n,2) for n in t)>D(m): return False
    return star_ok(d,t) and tri_ok(d,t)
def dele(t,j):
    r=list(t); r[j]-=1
    return tuple(sorted((x for x in r if x),reverse=True))
@lru_cache(None)
def starviol(d):
    """no-singleton Maxwell-passing star violators"""
    out=set()
    for p in range(0,D(d+1)+1):
        g=0
        while D(g)<=p+g: g+=1
        for x in range(g,d+2):
            for rest in parts(d+1-x,min(d+1-x,p+x),2):
                r=(p+x,)+rest
                W=sum(max(0,D(n-p)-n) for n in r)
                need=sum(comb(n,2) for n in r)-D(p)
                for n1 in range(max(2,-(-need//(p+1))),W):
                    out.add(tuple(sorted((n1,)+r,reverse=True)))
    return frozenset(out)
@lru_cache(None)
def triviol(d):
    """no-singleton Maxwell-passing: triangle (positive z on all 3 pairs) violated. rest rho=N-a-b-c;
    z_bc=b+c-m>=1, m=a+b+c+rho-d-1 -> a<=d-rho, same for all"""
    out=set()
    for rho in range(0,d):
        if rho==1: continue
        M=d-rho
        for a in range(2,M+1):
            for b in range(2,a+1):
                for c in range(2,b+1):
                    m=a+b+c+rho-d-1
                    if m<1: continue
                    if D(a+b-m)+D(a+c-m)+D(b+c-m)-D(a+b+c-2*m)<=a+b+c: continue
                    c0=comb(a,2)+comb(b,2)+comb(c,2)
                    if c0>D(m): continue
                    for r in parts(rho,rho,2):
                        if c0+sum(comb(n,2) for n in r)<=D(m): out.add(tuple(sorted((a,b,c)+r,reverse=True)))
    return frozenset(out)
def viol(d): return starviol(d)|triviol(d)
def bases(d):
    F=viol(d)
    # deletion of a 2-part goes to d-1; those are covered since phi handles cone
    cand=set(minimal(d))
    for t in F:
        for j in range(len(t)):
            r=list(t); r[j]+=1; cand.add(tuple(sorted(r,reverse=True)))
        cand.add(t+(2,)) # t with an extra single -> 2? handled via d-1
    if d>=3:
        for t in viol(d-1): cand.add(tuple(sorted(t+(2,),reverse=True)))
    out=[]
    for t in cand:
        if t[0]>d or not phi(d,t): continue
        if any(phi(d,dele(t,j)) for j in range(len(t))): continue
        out.append(t)
    return sorted(out),F
def merge_red(d,t):
    for i in range(len(t)):
        for j in range(i):
            r=[t[x] for x in range(len(t)) if x not in(i,j)]+[t[i]+t[j]]
            if len(r)>=2 and phi(d,tuple(sorted(r,reverse=True))): return tuple(sorted(r,reverse=True))
def contr(d,t):
    """choose I, |I|=g>=2, sum(n_i-1)<=m, t-1_I phi in d+1-g"""
    m=sum(t)-d-1
    k=len(t)
    def rec(i,I,S):
        if len(I)>=2 and d+1-len(I)>=1:
            r=tuple(sorted((n-(x in I) for x,n in enumerate(t)),reverse=True))
            r=tuple(x for x in r if x)
            if phi(d+1-len(I),r): return tuple(t[x] for x in I),r
        for x in range(i,k):
            if S+t[x]-1<=m:
                z=rec(x+1,I+[x],S+t[x]-1)
                if z: return z
    return rec(0,[],0)
def gale_rank(d,t,rng):
    N=sum(t); m=N-d-1; n1=t[0]
    X=[]
    for u in range(N):
        X.append([int(a==u) for a in range(m)] if u<n1 else [rng.randrange(P) for _ in range(m)])
    rows=[];o=n1
    idx=[(a,b) for a in range(m) for b in range(a,m) if not(a<b<n1)]
    for n in t[1:]:
        for u in range(o,o+n):
            for v in range(o,u):
                x,y=X[u],X[v]
                rows.append([ (x[a]*y[b]+x[b]*y[a] if a!=b else x[a]*y[a]) for a,b in idx])
        o+=n
    return rank_mod(rows)+comb(n1,2)
if __name__=="__main__":
    rng=random.Random(1)
    for d in range(2,int(sys.argv[1])+1):
        t0=time.time()
        B,F=bases(d)
        small=[t for t in F if t[0]<=d]
        a=[];bb=[];cc=[]
        for t in B:
            if merge_red(d,t): a.append(t)
            elif contr(d,t): bb.append(t)
            else: cc.append(t)
        bad=[]
        for t in cc:
            c=sum(comb(n,2) for n in t)
            r=gale_rank(d,t,rng)
            if r!=c: bad.append((t,c-r))
        print(d,"viol",len(F),"n1<=d:",len(small),"bases",len(B),"merge",len(a),"contr",len(bb),"left",len(cc),cc[:6],"BAD",bad,"%.1fs"%(time.time()-t0),flush=True)
