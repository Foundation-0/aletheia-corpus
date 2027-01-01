"""Frozen enuminous development set. Exact proposal laws, no use of holdout."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path

data = Path(__file__).resolve().parent.parent/'portal_enuminous/clones/RSI/examples/frozen_demo/development_cases.json'
cases = json.loads(data.read_text())
sizes = (3,3,2,2,3)
S = list(product(*map(range,sizes)))
base,trap = (1,1,0,0,1),(2,2,1,1,0)


def score(p):
    x,y,r,b,c = p
    def value(item):
        a = item['supports']>x
        z = item['contradictions']>y
        pred = c if a and z else int(a)+2*int(z)
        if (r and not item['provenance_verified']) or (b and not item['bridge_verified']):
            pred = 0
        truth = ('UNRESOLVED','SUPPORTED','CONTRADICTED').index(item['truth'])
        return 1 if pred==truth else (-2 if pred else 0)
    return sum(map(value,cases))


A = {p:score(p) for p in S}
goal = {p:int(A[p]==len(cases)) for p in S}


def kernel(p,k):
    # Change one coordinate in (x, y-kx, r, b, c), then decode, retaining multiplicity.
    for i,n in enumerate(sizes):
        for d in range(1,n):
            q = list(p)
            q[i] = (q[i]+d)%n
            if i==0:
                q[1] = (q[1]+k*d)%3
            q = tuple(q)
            yield from [q if A[q]>A[p] else p]*(2 if n==2 else 1)


T = [{p:list(kernel(p,k)) for p in S} for k in range(3)]


def advance(v,K):
    return {p:sum(v[q] for k in K for q in T[k][p]) for p in S}


for a,b in [(0,1),(1,2)]:
    x = y = z = goal
    print('charts',a,b,'steps, split parents, H(base), R(base), H(trap), R(trap)')
    for n in range(1,65):
        x,y,z = advance(x,[a]),advance(y,[b]),advance(z,[a,b])
        if n in (1,2,3,4,5,10,64):
            def rates(p):
                return F(x[p]+y[p],2*10**n),F(z[p],20**n)
            print(n,sum(u!=v for u,v in map(rates,S)),*rates(base),*rates(trap))
    print('ppm floor',*[p*10**6//1 for p in rates(base)])
    for i,j in [(a,b),(b,a)]:
        v = goal
        for k in [j]*32+[i]*32:  # apply to terminal observable in reverse schedule order
            v = advance(v,[k])
        print('32 each, first',i,'then',j,'ppm floor',v[base]*10**6//10**64)
