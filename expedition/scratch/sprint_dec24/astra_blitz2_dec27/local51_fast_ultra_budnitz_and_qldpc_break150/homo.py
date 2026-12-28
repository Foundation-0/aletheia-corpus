from itertools import combinations
from collections import defaultdict
from portal_maps import rank2, verify

def test(A,B):
    n = 26
    H = [sum(1 << ((s+t) % n) for s in A) | sum(1 << (n+(s+t) % n) for s in B)
         for t in range(n)]
    verify(not any((x & y).bit_count() % 2 for x in H for y in H))
    cols = [sum(((h >> j)&1) << i for i,h in enumerate(H)) for j in range(2*n)]
    rank = rank2(H)
    parts = defaultdict(list)
    for size in range(0, 6):
        best = 20
        wit = None
        for J in combinations(range(2*n),size):
            x, s = 0, 0
            for j in J:
                x |= 1<<j
                s ^= cols[j]
            for y in parts[s]:
                v = x ^ y
                if v.bit_count() < best and rank2(H+[v]) > rank:
                    best, wit = v.bit_count(), [j for j in range(2*n) if v>>j & 1]
            parts[s].append(x)
        if wit:
            return dict(rank=rank,k=2*n-2*rank,d=best,witness=wit)
    raise ValueError('limit')

A, B = [0, 1, 2, 6, 10, 13], [0, 2, 8, 9, 12, 13]
for y in (A,B):
    print(test(A,y))
