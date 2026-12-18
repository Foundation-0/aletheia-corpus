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
for s in range(1,9):
    d=3*(1<<s)
    mod=1<<(s+5)
    N=d+300
    B=bell_mod_table(mod,N)
    bad=[]
    for n in range(N-d):
        diff=(B[n+d]-B[n])%mod
        vd=v2(diff)
        vb=v2(B[n])
        pred=s+vb
        if vd<pred: bad.append((n,vd,vb,pred))
    print("s",s,"violations",bad[:5],"count",len(bad))
