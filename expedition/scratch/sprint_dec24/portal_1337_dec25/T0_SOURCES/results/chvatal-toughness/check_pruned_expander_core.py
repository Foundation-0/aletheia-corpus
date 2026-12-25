from itertools import combinations

def sets(V):
    return [set(s) for k in range(len(V)+1) for s in combinations(V,k)]

def edge(a,b):
    return tuple(sorted((a,b)))

def edges(P):
    return {edge(a,b) for a,b in zip(P,P[1:]+P[:1])}

def cycle(E,n):
    A=[[] for _ in range(n)]
    for a,b in E:
        A[a].append(b); A[b].append(a)
    if any(len(l)!=2 for l in A):
        return False
    S={0};Q=[0]
    while Q:
        for b in A[Q.pop()]:
            if b not in S:
                S.add(b);Q.append(b)
    return len(S)==n

V=tuple(range(6)); U=sets(V); B=list(combinations(V,2))
count=0
for mask in range(1<<len(B)):
    A=[set() for _ in V]
    for i,(a,b) in enumerate(B):
        if (mask>>i)&1: A[a].add(b); A[b].add(a)
    N={frozenset(S):set().union(*(A[a] for a in S))-S for S in U}
    for m in (1,2,3):
        for D in (1,2,3):
            small=[S for S in U if len(S)<=2*m]
            f=lambda S:D*len(S)-len(N[frozenset(S)])
            best=max(small,key=f)
            if len(best)>=m: continue
            for Y in U:
                if len(Y)<=m and not Y&best:
                    assert len(N[frozenset(Y)]-best)>=D*len(Y)
            count+=1

switches=0;singletons=0
for n in range(4,9):
    P=tuple(range(n))
    E=edges(P)
    for X in sets(P):
        starts=[i for i in X if (i-1)%n not in X]
        for x,y in combinations(starts,2):
            a,b=(x-1)%n,(y-1)%n
            D=E-{edge(a,x),edge(b,y)} | {edge(x,y),edge(a,b)}
            assert cycle(D,n)
            assert sum((i in X)^(j in X) for i,j in D)==2*len(starts)-2
            switches+=1
        if starts:
            outside=[i for i in P if i not in X and (i-1)%n in X]
            ports=[]; Z=set()
            for s in outside:
                j=s
                while (j+1)%n not in X:
                    j=(j+1)%n
                if s==j: Z.add(s)
                else: ports.extend([s,j])
            assert len(ports)==len(set(ports))
            assert not (set(ports)&Z)
            if n-len(X)>len(starts): assert ports
            singletons+=bool(Z)

print(f"Checked {count} structurally applicable maximum-deficit instances, "
      f"{switches} literal cycle switches and {singletons} singleton-run patterns.")
