import sys, time, json
sys.path.insert(0,".")
import mu_lib as M
from math import gcd

def optimal_generators(n, t):
    """All unit-normalized optimal generators (1,a,b) with a<=b in 0..half whose
    min_j max norm == t (assuming threshold t attainable and t+1 not)."""
    half=n//2
    all_mask=(1<<(t-1))-1
    cover=[0]*(half+1)
    for a in range(0,half+1):
        m=0
        for j in range(1,t):
            if M.cnorm(j*a,n)>=t:
                m|=1<<(j-1)
        cover[a]=m
    res=[]
    for a in range(0,half+1):
        need=all_mask ^ cover[a]
        for b in range(a,half+1):
            if (cover[b]&need)==need:
                # verify exact min norm = t (not just >=t? threshold t is optimal so >=t implies =t)
                res.append((a,b))
    return res

def congruence_ok(m, a, b):
    n=m**3+1
    d1=m+1; d2=m*m-m+1
    # a ≡ ±m mod d1, b ≡ ±m^2 mod d2, or swapped assignment
    def in_set(x, mod, target):
        r=x%mod; tr=target%mod
        return r==tr or r==(-tr)%mod
    return (in_set(a,d1,m) and in_set(b,d2,m*m)) or (in_set(b,d1,m) and in_set(a,d2,m*m))

print("=== R=2 exact mu table m=2..15 and V2-4 optimal generator congruence ===", flush=True)
r2={}
for m in range(2,16):
    n=m**3+1; t0=time.time()
    mu,w = M.exact_mu_r2(n, m*m)
    r2[m]=(n,mu,w)
    print(f"m={m} n={n} mu={mu} gap={m*m-mu} witness={w} time={round(time.time()-t0,2)}", flush=True)
print("TABLE_R2=", json.dumps({str(k):v for k,v in r2.items()}), flush=True)

print("\n=== V2-4 congruence test on all optimal generators m=2..10 ===", flush=True)
for m in range(2,11):
    n=m**3+1; mu=r2[m][1]
    opts=optimal_generators(n,mu)
    bad=[(a,b) for a,b in opts if not congruence_ok(m,a,b)]
    good=[(a,b) for a,b in opts if congruence_ok(m,a,b)]
    print(f"m={m} mu={mu} num_opts(a<=b)={len(opts)} congruence_ok={len(good)} not_ok={len(bad)} opts_sample={opts[:6]}", flush=True)
    if not good:
        print(f"  V2-4 FAIL minimal m={m}: all {len(opts)} optimal unit-normalized generators violate congruence; sample {opts[:5]}", flush=True)
