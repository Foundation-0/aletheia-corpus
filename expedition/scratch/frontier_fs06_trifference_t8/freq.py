from itertools import combinations,product
from collections import Counter
W=list(product(range(3),repeat=6))
for q in (10,11,12,13):
 c=Counter()
 for l in open(str(q+600)+'.txt'):
    cols=list(zip(*(W[int(i)] for i in l.split())))
    f=[r.count(a) for r in cols for a in range(3)]
    mx=max(max(Counter(zip(x,y)).values()) for x,y in combinations(cols,2))
    c[min(f),max(f),mx]+=1
 print(q,sorted(c.items()))
