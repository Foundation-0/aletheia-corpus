from math import comb

def bell_mod_table(m, N):
    B=[0]*(N+1)
    B[0]=1%m
    for n in range(N):
        s=0
        # B[n+1]=sum_{k=0}^n C(n,k) B[k]
        for k in range(n+1):
            s += comb(n,k)*B[k]
        B[n+1]=s%m
    return B

def find_period(B, m, maxp=None):
    N=len(B)-1
    if maxp is None: maxp=N//2
    for k in range(1,maxp+1):
        ok=True
        for i in range(0,N-k+1):
            if B[i+k]!=B[i]: ok=False;break
        if ok: return k
    return None

for m in range(1,61):
    # estimate N adaptively
    N=200
    while True:
        B=bell_mod_table(m,N)
        p=find_period(B,m,N//3)
        if p is not None and N>=3*p+10: break
        N*=2
        if N>20000: break
    print(m,p, "N",N)
