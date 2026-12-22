"""stdin: 'W n' then n lines 'adjmask x y z'. Round to integer vectors, check K4-freeness and the ratio over Q."""
import sys
from fractions import Fraction as Q
from itertools import combinations
L=sys.stdin.read().split('\n');n=int(L[0].split()[1]);r=[l.split() for l in L[1:n+1]]
adj=[int(a[0]) for a in r];m=max(abs(float(c)) for a in r for c in a[1:])
E=lambda i,j:adj[i]>>j&1
assert all(E(i,j)==E(j,i) and not E(i,i) for i in range(n) for j in range(n))
assert not any(all(E(a,b) for a,b in combinations(s,2)) for s in combinations(range(n),4))
for K in (5,10,30,100):
    X=[[round(K*float(c)/m) for c in a[1:]] for a in r];N=D=0
    for i in range(n):
        for j in range(n):
            p=sum(a*b for a,b in zip(X[i],X[j]));D+=p*p
            if E(i,j) and p>0:N+=p*p
    print("scale",K,"ratio",Q(N,D),float(Q(N,D)),"exceeds 2/3:",3*N>2*D)
    if 3*N>2*D:print("edges",[(i,j) for i in range(n) for j in range(i+1,n) if E(i,j)],"X",X);break
