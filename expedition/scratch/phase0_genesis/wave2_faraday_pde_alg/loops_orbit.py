"""Generate principal isotopes of one order-six square and relabelings fixing the unit."""
from itertools import permutations,product
from collections import Counter
from time import process_time
digits="012345103254240513351402425130534021"
X=range(6)
T=[tuple(map(int,digits[6*i:6*i+6])) for i in X]
tables=set()
summary=Counter()
for x,y in product(X,repeat=2):
    # Identify row and column labels by the maps r -> r*y, c -> x*c.
    r,c=[row[y] for row in T],T[x]
    e=c[y]
    B=[[T[r.index(i)][c.index(j)] for j in X] for i in X]
    assert all(B[e][i]==B[i][e]==i for i in X)
    adj=[{i} for i in X]
    a=0
    for i,j,k in product(X,repeat=3):
        u,v=B[B[i][j]][k],B[i][B[j][k]]
        a+=u!=v
        for z in adj[u]|adj[v]:
            adj[z]=adj[u]|adj[v]
    n=tuple(sorted(len(s) for i,s in enumerate(adj) if i==min(s)))
    J=sum(B[i][k]==B[j][l] and B[i][l]==B[j][k] and e in (B[i][k],B[i][l])
          for i in X for j in range(i) for k in X for l in range(k))
    summary[J,a,n]+=1
    for perm in permutations(set(X)-{e}):
        p=(e,)+perm
        tables.add(tuple(p.index(B[i][j]) for i in p for j in p))
print(sorted(summary.items()),len(tables),process_time())
assert len(tables)==540 and summary=={(5,44,(2,4)):8,(5,48,(1,1,4)):4,
                                       (7,44,(2,4)):8,(7,56,(6,)):16}
