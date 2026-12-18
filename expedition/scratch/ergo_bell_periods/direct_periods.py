import time, sys

def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B

def check_period(B, k, upto):
    for i in range(upto+1):
        if B[i+k]!=B[i]: return False
    return False

def verify(m, P, extra):
    N=P+extra
    B=bell_mod_table(m,N)
    ok=all(B[i+P]==B[i] for i in range(N-P+1))
    # minimal: check divisors of P: any proper period must divide P (true for sequence with period P: minimal period divides P)
    divs=[]
    for d in range(1,P):
        if P%d==0:
            if all(B[i+d]==B[i] for i in range(N-d+1)):
                divs.append(d)
    return ok, divs, B

tests=[(2,3),(4,12),(8,24),(16,48),(32,96),(64,192),(128,384),(256,768),
       (3,13),(9,39),(27,117),(81,351),(243,1053),(729,3159),
       (5,781),(25,3905)]
for m,P in tests:
    t=time.time()
    extra=min(max(200, P//2), 3000)
    N=P+extra
    B=bell_mod_table(m,N)
    ok=all(B[i+P]==B[i] for i in range(N-P+1))
    proper=[]
    for d in range(1,P):
        if P%d==0 and all(B[i+d]==B[i] for i in range(N-d+1)):
            proper.append(d)
    print(f"m={m} P={P} ok={ok} proper_periods={proper} time={time.time()-t:.1f}s", flush=True)
