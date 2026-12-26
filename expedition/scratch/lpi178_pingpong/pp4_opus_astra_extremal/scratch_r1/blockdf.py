# Search cyclic block: points Z_p ∪ {inf}, p=2k-1; base blocks T1={inf}∪F1 (|F1|=k-1), T2=F2 (|F2|=k).
# Need every nonzero difference exactly k-1 times (ordered) across F1,F2.
import itertools, sys, time
def diffs(F,p):
    c=[0]*p
    for a in F:
        for b in F:
            if a!=b: c[(a-b)%p]+=1
    return c
def search(k,limit=None):
    p=2*k-1; sols=[]
    # WLOG 0 in F1 (translate) ; F2 arbitrary
    D2={}
    for F2 in itertools.combinations(range(p),k):
        D2.setdefault(tuple(diffs(F2,p)),F2)
    for rest in itertools.combinations(range(1,p),k-2):
        F1=(0,)+rest; d1=diffs(F1,p)
        need=tuple([0]+[k-1-d1[i] for i in range(1,p)])
        if need in D2: return F1,D2[need]
    return None
for k in range(2,int(sys.argv[1])+1):
    t=time.time(); r=search(k); print(k, 2*k-1, r, f"{time.time()-t:.1f}s", flush=True)
