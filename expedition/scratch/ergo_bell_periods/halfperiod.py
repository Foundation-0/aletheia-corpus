def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B
def v2(x):
    if x==0: return 999
    v=0
    while x%2==0: v+=1;x//=2
    return v
for t in range(0,13):
    d=3*(1<<t)
    mod=1<<14
    N=d+5
    B=bell_mod_table(mod,N)
    diff=(B[d]-B[0])%mod
    print("t",t,"d",d,"B_d mod 2^14",B[d],"v2(B_d-1)",v2(diff))
