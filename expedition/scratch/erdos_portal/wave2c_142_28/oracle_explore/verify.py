from pathlib import Path
s=Path('normal_oracle.py').read_text().split("if __name__")[0]
s=s.replace('return []','yield []\n            return').replace('answer = search(live & compatible[i], rest)\n            if answer is not None:\n                return [labels[i]] + answer','for answer in search(live & compatible[i], rest):\n                yield [labels[i]] + answer')
exec(s)
from collections import Counter
from functools import lru_cache
from itertools import combinations
V=set(range(32))
@lru_cache(None)
def force(B):
    if not any(a^b in B for a,b in combinations(B,2)):raise AssertionError(('triangle',B))
    A=V-B-{0}
    out=set(A)
    for x,y in combinations(A,2):
        if x^y in B:continue
        for z in A:
            if z<=y or z^x in B or z^y in B:continue
            for w in A:
                if w<=z or w^x in B or w^y in B or w^z in B:continue
                out.intersection_update([x,y,z,w,x^y,x^z,x^w,y^z,y^w,z^w])
    return out
for H in [set(range(8)),{*range(7),8}]:
    c=Counter()
    for n,L in enumerate(cover(set(range(32))-H)):
        B={q:frozenset(p^q for p,v in L if not ((p^q)&v).bit_count()%2) for q in H}
        W={q:force(B[q]) for q in H}
        exc=next((i for i in H if all(p^q in W[p] and p^q in W[q] for p,q in combinations(H-{i},2))),None)
        if exc==None:raise AssertionError((L,B,W))
        c[tuple(sorted(map(len,B.values())))]+=1
    print(c,force.cache_info(),flush=True)
