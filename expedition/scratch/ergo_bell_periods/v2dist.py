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
for s in [2,3,4]:
    d=3*(1<<s); mod=1<<(s+6); N=d+120
    B=bell_mod_table(mod,N)
    print("s",s)
    for r in range(12):
        vals=[]
        for n in range(r,N-d,12):
            diff=(B[n+d]-B[n])%mod
            vals.append(v2(diff))
        print(" n%12=",r,"vd set",sorted(set(vals)),"v2B",v2(B[r]))
