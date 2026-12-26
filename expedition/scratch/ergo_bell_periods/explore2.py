def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        # sum C(n,k) B[k]
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B

def period_from_table(B, N):
    # find smallest k <= N//3 with B[i+k]==B[i] for i=0..N-k
    for k in range(1,N//3+1):
        if all(B[i+k]==B[i] for i in range(0,N-k+1)):
            return k
    return None

for m in range(1,41):
    N=600
    B=bell_mod_table(m,N)
    p=period_from_table(B,N)
    print(m,p, flush=True)
