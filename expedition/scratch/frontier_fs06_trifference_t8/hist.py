from collections import Counter
from itertools import product,combinations
W=list(product(range(3),repeat=6))
for r in (13,12,11,10):
 hist=Counter()
 for l in open(str(600+r)+'.txt'):
    B=[W[int(i)] for i in l.split()]
    P=tuple(sorted(''.join(map(str,sorted(c.count(a) for a in range(3)))) for c in zip(*B)))
    d=min(sum(a!=b for a,b in zip(x,y)) for x,y in combinations(B,2))
    hist[d,max(int(p[2]) for p in P),int(P[0][0])]+=1
 print(r, sorted(hist.items()))
