"""Auxiliary census. Weights count all labelings and sign switches."""
from itertools import permutations,combinations,product
from collections import Counter
from time import process_time
import sys
from miracle_w3a_signed import smith
def graphs(n,skew):
    pairs=list(combinations(range(n),2))
    bits={p:1<<k for k,p in enumerate(pairs)}
    if skew: supports=[(pairs,1)]
    else:
        perm=[[bits[tuple(sorted((p[i],p[j])))] for i,j in pairs] for p in permutations(range(n))]
        seen=bytearray(1<<len(pairs))
        supports=[]
        for m in range(len(seen)):
            if seen[m]: continue
            idx=[i for i in range(len(pairs)) if m>>i&1]
            orbit={sum(p[i] for i in idx) for p in perm}
            for z in orbit: seen[z]=1
            supports.append(([pairs[i] for i in idx],len(orbit)))
    for edges,weight in supports:
        a=[[0]*n for i in range(n)]
        groups=list(range(n))
        chords=[]
        for i,j in edges:  # switch a maximal forest positive
            x,y=groups[i],groups[j]
            if x==y: chords.append((i,j))
            else:
                groups=[x if z==y else z for z in groups]
                weight*=2
                a[i][j],a[j][i]=1,skew or 1
        for signs in product((-1,1),repeat=len(chords)):
            for (i,j),s in zip(chords,signs): a[i][j],a[j][i]=s,(skew or 1)*s
            yield [r[:] for r in a],weight
def structured():
    for n in range(1,9):
        for v in product(range(-1,2),repeat=n): yield [list(v[-i:]+v[:-i]) for i in range(n)],1
    for n in [1,2,4,8,16]: yield [[(-1)**((i&j).bit_count()) for j in range(n)] for i in range(n)],1
    for q in [3,5,7,11,13,17,19]:
        a=[[(pow(i-j,q//2,q)+1)%q-1 for j in range(q)] for i in range(q)]
        if q%4==3: yield [[1]*(q+1)]+[[-1]+[x+(i==j) for j,x in enumerate(r)] for i,r in enumerate(a)],1
        yield a,1

def run(name,it,expected):
    start,h,count=process_time(),Counter(),0
    for a,w in it:
        count+=1
        h[len(a),smith(a)]+=w
    assert (h.total(),len(h))==expected
    q=sum((n-len(d))*w for (n,d),w in h.items())
    mod2=sum((n-sum(x%2 for x in d))*w for (n,d),w in h.items())
    five=sum(w for (_,d),w in h.items() if d and d[-1]%5==0)
    print(name,count,h.total(),len(h),q,mod2,five,'CPU',round(process_time()-start,4),flush=True)
    if '--profiles' in sys.argv:
        for (n,d),w in sorted(h.items()): print(name,n,d+(0,)*(n-len(d)),w)
print("family computations weighted profiles Q-nullity-sum F2-nullity-sum with-5-torsion")
for skew in (-1,0):
    run('skew' if skew else 'signed',(g for n in range(1,8) for g in graphs(n,skew)),(2131019,14) if skew else (10474761919,239))
run('structured',structured(),(9856,188))
