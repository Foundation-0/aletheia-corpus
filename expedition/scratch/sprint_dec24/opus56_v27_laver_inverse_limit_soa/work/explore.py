import sys
def comp(m):
    N=1<<m
    R=[None]*N
    R[0]=list(range(N))
    for a in range(N-1,0,-1):
        r=[a]; x=a
        while x!=N-1:
            y=R[x+1]; x=y[a%len(y)]; r.append(x)
        R[a]=r
    return R
K=int(sys.argv[1])
pairs=None
for m in range(1,K+1):
    R=comp(m);N=1<<m
    zeros=lambda a:m-bin(a).count('1')
    M={a for a in range(N) if len(R[a])==1<<zeros(a)}
    # deposit check
    ok=all(set(R[a])=={c for c in range(N) if c&a==a} for a in M) if m<=8 else None
    sup=all(all(c&a==a for c in R[a]) for a in range(N))
    idem=[a for a in range(N) if R[a][a%len(R[a])]==a]
    P=[a for a in M if (N-1-a) in M]
    cnt={}
    for a in P: cnt.setdefault(zeros(a),[]).append(format(a,'0%db'%m))
    print(m,len(M),ok,sup,'idem ok',idem==[0]+[N-(1<<k) for k in range(m-1,-1,-1)],'pairs',len(P),{k:len(v) for k,v in sorted(cnt.items())})
    if m<=7: print({k:sorted(v)[:8] for k,v in sorted(cnt.items())})
    single=[t for t in range(m) if (1<<t) in M]; print('  single max',single)
