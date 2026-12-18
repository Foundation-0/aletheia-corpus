def bell_mod_table(m, N):
    B=[0]*(N+1); B[0]=1%m
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s%m
    return B
def bell_exact(N):
    B=[0]*(N+1); B[0]=1
    for n in range(N):
        s=0; c=1
        for k in range(n+1):
            s += c*B[k]
            c = c*(n-k)//(k+1)
        B[n+1]=s
    return B
E=bell_exact(25)
M=bell_mod_table(16384,25)
for n in range(25):
    print(n, E[n], E[n]%16384, M[n], E[n]%16384==M[n])
