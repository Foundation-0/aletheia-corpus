# Solve W_{2,k} x = R, sum x = n, x>=0 integer, with exact graph-level target R from circulant designs.
import sys, itertools, time, json
from ortools.sat.python import cp_model
from law import law_profile
from collections import Counter
def circ(k, deg, extra=None):
    """edge set of circulant deg-regular graph on Z_k (vertex labels 0..k-1)."""
    S=set()
    for d in range(1,deg//2+1): S|={d,k-d}
    if deg%2: S.add(k//2)  # requires k even
    E={frozenset((i,(i+d)%k)) for i in range(k) for d in S}
    return E
def target(k,n):
    N=2*k*(2*k-1); K=k*(k-1); q,s=divmod(n*K,N); P=4*k-2
    prof,c=law_profile(k,n); V=range(2*k); R={}
    if n%2==0:
        r=[n//2]*(2*k); beta=(k-1)*n//2-(2*k-1)*q
        # beta-regular Z_k-invariant graph on A∪B: use circulant on Z_{2k} (invariant under shift by 2 ~ Z_k)
        S=set()
        for d in range(1,beta//2+1): S|={d,2*k-d}
        if beta%2: S.add(k)
        lab=lambda v: 2*v if v<k else 2*(v-k)+1
        E={frozenset((a,b)) for a in V for b in V if a<b and (lab(b)-lab(a))%(2*k) in S}
        for a,b in itertools.combinations(V,2): R[a,b]=q+(frozenset((a,b)) in E)
    else:
        r=[(n+1)//2]*k+[(n-1)//2]*k
        if c==0:
            g=(k-1)*(n-1)//2-(2*k-1)*q
            for a,b in itertools.combinations(V,2):
                if b<k: R[a,b]=q+1
                elif a>=k: R[a,b]=q
                else: R[a,b]=q+(((b-k)-a)%k<g)
        else:
            j0=((n%P)-1)//4; bump=c-k*min(j0,k-1-j0)
            if bump:
                import graphdesign
                Rg,Bg,rg=graphdesign.target(k,n); return Rg,Bg,rg
            if q-1 in prof: base=q; jd=j0; lo,hi=(base,base+1),(base-1,base)
            else: base=q+1; jd=k-1-j0
            E=circ(k,jd)
            for a,b in itertools.combinations(V,2):
                e=frozenset((a%k,b%k))
                if b<k: R[a,b]=(base if e in E else base+1) if base==q else (base+1 if e in E else base)
                elif a>=k: R[a,b]=(base-1 if e in E else base) if base==q else (base if e in E else base-1)
                else: R[a,b]=base
    B={(a,b):R[a,b]-r[a]-r[b]+n for (a,b) in R}
    return R,B,r
def solve(k,n,timeout,workers=16,sym=True):
    R,B,r=target(k,n)
    prof0,c0=law_profile(k,n)
    if n%2==1 and c0 and c0%2==0 and k%2==1 and (c0//2)*2==c0 and c0!=k*min(((n%(4*k-2))-1)//4,k-1-((n%(4*k-2))-1)//4): sym=False
    if R is None: return "BUMP-SKIP",None
    prof,c=law_profile(k,n)
    if dict(Counter(list(R.values())+list(B.values())))!=prof: return "TARGET-MISMATCH",None
    V=range(2*k)
    sh=lambda v: (v+1)%k if v<k else k+((v-k+1)%k)
    types=list(itertools.combinations(V,k))
    if sym:
        seen=set(); orbits=[]
        for t in types:
            if t in seen: continue
            orb=[]; cur=t
            while cur not in orb:
                orb.append(cur); cur=tuple(sorted(sh(v) for v in cur))
            seen|=set(orb); orbits.append(orb)
    else: orbits=[[t] for t in types]
    m=cp_model.CpModel(); y=[m.NewIntVar(0,n,"") for _ in orbits]
    m.Add(sum(len(o)*v for o,v in zip(orbits,y))==n)
    for a,b in itertools.combinations(V,2):
        m.Add(sum(v*sum(1 for t in o if a in t and b in t) for o,v in zip(orbits,y))==R[a,b])
    for a in V:
        m.Add(sum(v*sum(1 for t in o if a in t) for o,v in zip(orbits,y))==r[a])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=workers
    st=s.Solve(m)
    cols=None
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        cols=[t for o,v in zip(orbits,y) for _ in range(s.Value(v)) for t in o]
    return s.StatusName(st),cols
if __name__=="__main__":
    k=int(sys.argv[1]); ns=eval(sys.argv[2]); to=float(sys.argv[3]); out=sys.argv[4]
    import os
    res=json.load(open(out)) if os.path.exists(out) else {}
    for n in ns:
        t0=time.time(); st,cols=solve(k,n,to)
        print(f"k={k} n={n} {st} {time.time()-t0:.0f}s",flush=True)
        if cols:
            res[str(n)]={"status":st,"cols":[''.join(f"{v:x}" for v in c) for c in cols]}
            json.dump(res,open(out,"w"))
