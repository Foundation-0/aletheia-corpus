"""Small exact probes of potential receiver contracts. No product imports."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
from collections import Counter


def demand(test, info):
    if not test:
        raise ValueError(info)


def audit_assignments(n):
    counts = Counter()
    matching_masks = [(sum(1 << (i*n+j) for i,j in enumerate(p)), p)
                      for p in permutations(range(n))]
    for m in range(1 << (n*n)):
        ways = [p for mask,p in matching_masks if m & mask == mask]
        if not ways:
            counts["none"] += 1
            continue
        p = ways[0]
        reach = [sum(1 << j for j in range(n)
                     if i != j and (1 << (n*i+p[j])) & m) for i in range(n)]
        for j in range(n):
            for i in range(n):
                if reach[i] >> j & 1:
                    reach[i] |= reach[j]
        cycle = any(row >> i & 1 for i,row in enumerate(reach))
        demand(cycle == (len(ways)>1), (n,m,p))
        if cycle:
            counts["ambiguous"] += 1
        else:
            counts["unique"] += 1
            if (m & ((1 << n)-1)).bit_count() > 1:
                counts["first row ambiguous, globally unique"] += 1
    print(n, sorted(counts.items()))


for width in range(1,5):
    audit_assignments(width)

# Six 2-subsets of four sites. Only the three disjoint pairs can share.
masks = [i for i in range(16) if i.bit_count()==2]
for a,b in product(range(256),repeat=2):
    overlap=(a & b).bit_count()
    h=(a ^ b).bit_count()
    demand(2*overlap+h == a.bit_count()+b.bit_count(),(a,b))
    demand((overlap==0) == (h==a.bit_count()+b.bit_count()),(a,b))
demand(all(sum(not (a&b) for b in masks)==1 for a in masks),masks)
print("65536 binary pairs, three pairs of disjoint masks at weight two on four sites")

# Three fresh capacities are necessary at unit cost on a 4-hub network.
# Given three pairs 0--3 and one 0--2, initial capacities on 01,12,23 are 2,1,2.
supplies = {(0,1):2, (1,2):1, (2,3):2}
pairs = [(0,3)]*3+[(0,2)]
def d(i,j):
    return Q(int((i<2)!=(j<2)))
deficit=sum(d(*pair) for pair in pairs)-sum(c*d(*e) for e,c in supplies.items())
demand(deficit==3,deficit)
for a,b,c in product(range(4),repeat=3):
    demand(d(a,c)<=d(a,b)+d(b,c), (a,b,c))
# Three additions suffice when every new edge is eligible.
new=[(0,3)]*2+[(0,2)]
routes=[(0,1,2,3),(0,3),(0,3),(0,2)]
usage=Counter((x,y) for r in routes for x,y in zip(r,r[1:]))
demand(not (usage-(Counter(supplies)+Counter(new))), usage)
demand([(r[0],r[-1]) for r in routes]==pairs, routes)
print("minimum capacity purchases on four hubs", deficit)

