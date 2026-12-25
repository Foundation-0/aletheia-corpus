from itertools import combinations, permutations
from random import Random
from collections import Counter

def e(a,b):return tuple(sorted((a,b)))
def comp(V,E):
    V=set(V);cnt=0
    while V:
        Q={V.pop()};cnt+=1
        while Q:
            Z=({a for a,b in E if b in Q}|{b for a,b in E if a in Q})&V
            V-=Z;Q=Z
    return cnt
def allsets(V):
    for k in range(len(V)+1):
        for a in combinations(V,k):yield set(a)
rng=Random(20261214)
cuts=valid=virtual=repeated=0
for rep in range(350):
    s=rng.randint(2,5);j=rng.randint(1,3)
    S=list(range(s));Z=list(range(s,s+j))
    As=[];n=s+j
    for _ in range(j):
        As.append(list(range(n,n+rng.randint(1,3))))
        n=As[-1][-1]+1
    B=[];G={ab for ab in combinations(S,2) if rng.random()<0.4}
    for A in As:
        cp={e(a,b) for a in A for b in S if rng.random()<0.6}
        bset={b for b in S if any(e(a,b) in cp for a in A)}
        B.append(bset);G|=cp|set(combinations(A,2))
    J={ab for ab in G if set(ab)<=set(S)}
    for i in range(j):
        J|={e(Z[i],b) for b in B[i]}|set(combinations(sorted(B[i]),2))
    for W in allsets(S+Z):
        c=comp(set(S+Z)-W,J)
        if c>=2:
            base=set(S)|set().union(*map(set,As))
            assert comp(base-(W&set(S)),G)>=c,(S,As,B,W)
            cuts+=1
    best=None
    for Q in permutations(range(1,s+j)):
        C=(0,)+Q
        EC=[e(a,b) for a,b in zip(C,C[1:]+C[:1])]
        if not all(ab in J for ab in EC):continue
        loss=sum(ab not in G and set(ab)<=set(S) for ab in EC)
        if best is None or loss<best[0]:best=(loss,C)
        if loss==0:break
    if best is not None:
        C=best[1]
        assigned=[[] for i in range(j)]
        starts=[[] for i in range(j)]
        for i,z in enumerate(Z):
            f=C.index(z)
            a,b=C[f-1],C[(f+1)%len(C)]
            assert a in B[i] and b in B[i] and a!=b
            assigned[i].append(e(a,b)); starts[i].append(a)
        for a,b in zip(C,C[1:]+C[:1]):
            if a not in S or b not in S or e(a,b) in G:continue
            elig=[i for i,W in enumerate(B) if {a,b}<=W]
            assert elig
            i=rng.choice(elig); assigned[i].append(e(a,b)); starts[i].append(a); virtual+=1
        for i,P in enumerate(assigned):
            assert len(P)<=len(B[i])
            assert len(starts[i])==len(P)==len(set(starts[i]))
            assert all(e(a,b) not in G for a,b in combinations(starts[i],2)), (G,C,i,starts[i])
            assert max(Counter(v for ab in P for v in ab).values())<=2
            repeated+=len(P)-len(set(P))
        valid+=1
print(f"Checked {cuts} torso cuts, {valid} minimum-virtual-edge torso layouts, "
      f"{virtual} virtual assignments and {repeated} repeated pairs.")
