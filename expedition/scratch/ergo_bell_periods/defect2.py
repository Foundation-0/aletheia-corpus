def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B

for s in range(1,8):
    d=3 if s==1 else 3*(1<<(s))
    mod=1<<(s+1)
    N=4*d+50
    B=bell_mod_table(mod,N)
    u=[((B[n+d]-B[n])//(1<<s))%2 for n in range(N-d)]
    # check period d and constant
    per=all(u[n+d]==u[n] for n in range(len(u)-d))
    const=all(x==u[0] for x in u)
    # find minimal period of u
    mp=None
    for k in range(1,len(u)//2):
        if all(u[n+k]==u[n] for n in range(len(u)-k)): mp=k;break
    print("s",s,"d",d,"u0",u[:24],"period_d",per,"const",const,"minper",mp)
