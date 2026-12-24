def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B
N=3000
B=bell_mod_table(1<<10,N)
def minper(u):
    for k in range(1,len(u)//2+1):
        if all(u[n+k]==u[n] for n in range(len(u)-k)): return k
    return None
for j in range(8):
    u=[(B[n]>>j)&1 for n in range(N)]
    print("digit",j,"minper",minper(u),"first",u[:30])
