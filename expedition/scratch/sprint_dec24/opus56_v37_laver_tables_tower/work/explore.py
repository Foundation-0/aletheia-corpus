import sys
def table(m):
    N=1<<m; T=[None]*(N+1); T[N]=list(range(N+1))
    for a in range(N-1,0,-1):
        r=[0,a+1]
        while len(r)<=N: r.append(T[r[-1]][a+1])
        T[a]=r
    return T
def per(T,a,N): return next(b for b in range(1,N+1) if T[a][b]==N)
def v2(x):
    k=0
    while x%2==0: x//=2;k+=1
    return k
for m in range(0,10):
    T=table(m);N=1<<m
    P=[None]+[per(T,a,N) for a in range(1,N+1)]
    print(m,"p(1)",P[1] if m else P[1],"periods of 2^k",[P[1<<k] for k in range(m+1)],"periods of N-2^k",[P[N-(1<<k)] if k<m else P[N] for k in range(m+1)])
    if m<=6 :
        # f_a action
        bad=0; shifts=set()
        for a in range(1,N+1):
            f=[]
            for k in range(m+1):
                b=N-(1<<k) if k<m else N
                v=N-T[a][b]
                if v and v&(v-1): bad+=1
                f.append(v2(v) if v else m)
            o=v2(P[a])
            if any(f[k]!=m for k in range(o,m+1)) or any(f[k]>=f[k+1] for k in range(o)): bad+=1
            for b in range(1,N+1):
                if v2(T[a][b])!=f[v2(b)]: bad+=1
            if a<N and P[a]>N//2: bad+=1
            if any(((T[a][b]-1)&(a%N))!=a%N for b in range(1,N+1)): bad+=1
            if o>0 and all(f[k+1]==f[k]+1 for k in range(o)) : shifts.add((f[0],o))
        print("  action violations",bad,"shift pairs",sorted(shifts))
        # brief guess: elements with period 2^(m-k)
        from collections import Counter
        print("  period histogram",sorted(Counter(P[1:]).items()))
# single entry mutants incl column 1
def ld(T,N): 
    R=range(1,N+1)
    return all(T[a][T[b][c]]==T[T[a][b]][T[a][c]] for a in R for b in R for c in R)
for m in (1,2,3):
    N=1<<m;T=table(m);surv=[]
    for a in range(1,N+1):
        for b in range(1,N+1):
            o=T[a][b]
            for v in range(1,N+1):
                if v!=o:
                    T[a][b]=v
                    if ld(T,N): surv.append((a,b,o,v))
            T[a][b]=o
    print("mutant survivors",m,surv)
import itertools
# order N LD cyclic tables by recursion: exists iff N power of 2
def forced(N):
    # recursion a*(b+1)=(a*b)*(a+1), 
    T=table_n(N); return ld(T,N)
def table_n(N):
    T=[None]*(N+1); T[N]=list(range(N+1))
    for a in range(N-1,0,-1):
        r=[0,a+1]
        while len(r)<=N: r.append(T[r[-1]][a+1])
        T[a]=r
    return T
print("LD orders",[N for N in range(1,41) if forced(N)])
