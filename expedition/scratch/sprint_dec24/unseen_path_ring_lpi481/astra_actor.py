"""Rectangular Boolean relation actors and shocks in the real incidence matrices."""
from fractions import Fraction as F
from itertools import product


def pull(f,R):
    return {(i,j) for i,j in product(range(len(f)),repeat=2) if (f[i],f[j]) in R}


def compose(R,S):
    return {(i,k) for i,j in R for l,k in S if j==l}


def incidence(onto,mean):
    return [[F(y==i,onto.count(i) if mean else 1) for y in onto]
            for i in range(max(onto)+1)]


def mm(P,Q):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*Q)] for row in P]


def norms(P):
    return [sum(x*x for x in row) for row in P]


def centered(P):
    w = [x-y for x,y in zip(P[0],P[2])]
    return sum(x*x for x in w)-sum(w)**2/len(w)


def draw(ds):
    return [i for i,d in enumerate(ds) for _ in range(d)]


for n in range(3,9):
    # All possible middle witnesses, reachable through n -> 3 or with label 2 lost.
    for f in ([i%3 for i in range(n)],[i%2 for i in range(n)]):
        atoms = [{(i,j)} for i,j in product(range(3),repeat=2)]
        print(n,len(set(f)),sum(compose(pull(f,R),pull(f,S))!=pull(f,compose(R,S))
                               for R,S in product(atoms,repeat=2)), 'broken atom products / 81')

for mean in (False,True):
    for ds in ((2,2,4,1,1,1,1),(4,1,1,1,1,2,2)):
        I = incidence([0,1,2],mean)
        P = incidence(draw((1,2,4)),mean)
        Q = incidence(draw(ds),mean)
        B = (I,P,mm(P,Q))
        print('row means' if mean else 'raw',ds)
        for name,M in zip(('P','Q','PQ'),(P,Q,B[2])):
            print(name,'squared singular values',*sorted(norms(M)))
        print('diag Gramian',*map(sum,zip(*map(norms,B))),
              'zero-sum w gain²',sum(map(centered,B)))
