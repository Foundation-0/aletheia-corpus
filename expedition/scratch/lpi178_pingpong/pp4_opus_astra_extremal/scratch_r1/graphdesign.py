# Graph-level target designs (R,B,r) realising the law profile and satisfying the
# Graver-Jurkat-Wilson divisibility conditions, for every k and n with q>=1.
from law import law_profile
from collections import Counter
def regular_like(V, degs):
    """Simple graph on vertex list V with given degree sequence (Havel-Hakimi)."""
    rem={v:d for v,d in zip(V,degs)}; E=set()
    while True:
        vs=sorted([v for v in V if rem[v]>0], key=lambda v:-rem[v])
        if not vs: return E
        v=vs[0]; d=rem[v]; rem[v]=0
        others=sorted([u for u in V if u!=v and rem[u]>0 and frozenset((u,v)) not in E], key=lambda u:-rem[u])
        if len(others)<d: return None
        for u in others[:d]: E.add(frozenset((u,v))); rem[u]-=1
def bip_regular(A,B,g):
    k=len(A); return {frozenset((A[i],B[(i+s)%k])) for i in range(k) for s in range(g)}
def target(k,n):
    N=2*k*(2*k-1); K=k*(k-1); q,s=divmod(n*K,N); P=4*k-2
    R={}; Bc={}
    V=list(range(2*k)); A=V[:k]; Bv=V[k:]
    if n%2==0:
        r=[n//2]*(2*k); beta=(k-1)*n//2-(2*k-1)*q
        E=regular_like(V,[beta]*(2*k))
        for i in V:
            for j in V:
                if i<j: R[i,j]=q+(frozenset((i,j)) in E)
    else:
        r=[(n+1)//2]*k+[(n-1)//2]*k
        prof,c=law_profile(k,n)
        if c==0:
            g=(k-1)*(n-1)//2-(2*k-1)*q
            E=bip_regular(A,Bv,g)
            for i in V:
                for j in V:
                    if i<j:
                        if i<k and j<k: R[i,j]=q+1
                        elif i>=k and j>=k: R[i,j]=q
                        else: R[i,j]=q+(frozenset((i,j)) in E)
        else:
            j0=((n%P)-1)//4; bump=c-k*min(j0,k-1-j0)  # 0 or 1
            if q-1 in prof:   # deficit, centre q
                base=q; jd=j0
            else:             # surplus, centre q+1
                base=q+1; jd=k-1-j0
            # within-A: edges of H_A get (R,B)=(base,base-1) [deficit] ; non-edges (base+1,base)
            # Surplus: write in centre base=q+1 with roles of q-1 <-> q+2 swapped via complement trick
            dA=[jd+bump]+[jd]*(k-1); HA=regular_like(A,dA); HB=regular_like(Bv,dA)
            assert HA is not None and HB is not None, (k,n,dA)
            for i in V:
                for j in V:
                    if i<j:
                        e=frozenset((i,j))
                        if i<k and j<k: R[i,j]=base if e in HA else base+1
                        elif i>=k and j>=k: R[i,j]=base-1 if e in HB else base
                        else: R[i,j]=base+(1 if (bump and i==0 and j==k) else 0)
            if base==q+1:
                # surplus: the above used offsets (+1,0,-1) around base; recentre so that
                # within-A non-edges are (base,base-1) and edges (base+1,base): flip roles
                for i in V:
                    for j in V:
                        if i<j:
                            e=frozenset((i,j))
                            if i<k and j<k: R[i,j]=base+1 if e in HA else base
                            elif i>=k and j>=k: R[i,j]=base if e in HB else base-1
                            else: R[i,j]=base-(1 if (bump and i==0 and j==k) else 0)
    for (i,j),x in R.items(): Bc[i,j]=x-r[i]-r[j]+n
    return R,Bc,r
def check(k,n):
    R,B,r=target(k,n); N=2*k*(2*k-1)
    prof,c=law_profile(k,n)
    got=Counter(list(R.values())+list(B.values()))
    ok_prof = dict(got)==prof
    ok_rows = all(sum(R[min(i,j),max(i,j)] for j in range(2*k) if j!=i)==(k-1)*r[i] for i in range(2*k))
    ok_n = sum(r)==k*n
    return ok_prof and ok_rows and ok_n, prof, dict(got)
if __name__=="__main__":
    bad=0; tot=0
    for k in range(2,16):
        for n in range(2,12*(4*k-2)):
            N=2*k*(2*k-1); q=n*k*(k-1)//N
            if q<1: continue
            ok,p,g=check(k,n); tot+=1
            if not ok:
                bad+=1
                if bad<10: print("FAIL",k,n,p,g)
    print(f"graph-level targets: {tot-bad}/{tot} ok")
