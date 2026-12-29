import itertools
N=5;a=(0,1);b=(0,2)
def L(x):return x%N
def R(x):return N+x%N
X=[{L(g+s) for s in a}|{R(g+t) for t in b} for g in range(N)]
Z=[{L(h-t) for t in b}|{R(h-s) for s in a} for h in range(N)]
def span(S):
    out={frozenset()}
    for s in S: out|={o^frozenset(s) for o in out}
    return out
for k in (True,False):
    own,oth=(X,Z) if k else (Z,X)
    st=span(own)
    for s in (0,1):
        for t in (0,1):
            e={L(a[s]),R(b[t])} if k else {L(-b[t]),R(-a[s])}
            for q in range(10):
                f=e^{q}
                if len(f)==3 and all(len(f&o)%2==0 for o in oth) and frozenset(f) not in st:
                    M=next(m for w in range(1,5) for m in itertools.combinations(range(10),w) if all(len(set(m)&o)%2==0 for o in own) and len(set(m)&f)%2)
                    print(k,s,t,'q=',q,'M=',M)
    # reps & syndromes
    reps=[set()]+[{i} for i in range(10)]+[{R(g+t) for t in b} if k else {R(g-s) for s in a} for g in range(N)]
    syn=[sum((len(r&o)%2)<<i for i,o in enumerate(oth)) for r in reps]
    print(k,syn,len(set(syn)))
