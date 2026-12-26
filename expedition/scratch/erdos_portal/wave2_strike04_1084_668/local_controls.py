"""Evaluate the support, incidence, and harmonic controls outside the published tree."""
from pathlib import Path
from math import comb
from fractions import Fraction as Q
from itertools import combinations
import json
cert=json.loads(Path(__file__).with_name('ERDOS_1084_668_CERT.json').read_text())
def need(x):
    if not x:
        raise AssertionError('local comparison')
def determinant(matrix):
    a=[r[:] for r in matrix]
    det=Q(1)
    for k in range(len(a)):
        if a[k][k]==0:
            return 0
        det*=a[k][k]
        for i in range(k+1,len(a)):
            ratio=Q(a[i][k],a[k][k])
            a[i]=[x-ratio*y for x,y in zip(a[i],a[k])]
    return int(det)
def incidence_det(edges):
    n=max(max(e) for e in edges)+1
    return determinant([[sum(i in e and j in e for e in edges)
                         for i in range(n)] for j in range(n)])
triangle=[(0,1),(1,2),(2,0)]
cycle=triangle[:2]+[(2,3),(3,0)]
prism=triangle+[(i+3,j+3) for i,j in triangle]+[(i,i+3) for i in range(3)]
incidence=[incidence_det(g) for g in [triangle,cycle,prism]]
need(incidence==[4,0,216])
need(cert['oracle']['modular_ranks'][6]==8)
# Five points equally spaced on the 60-degree latitude, and its pole.
# Adjacent ring chords squared = 3(5-sqrt(5))/8 > 1.
need(7**2>9*5)
ratios={}
for d in (8,24):
    b=cert['bounds'][str(d)]
    fq=list(zip(map(Q,b['f']),map(Q,b['q'])))
    ratios[d]=[v*v/((comb(d+i-1,i)-(comb(d+i-3,i-2) if i>=2 else 0))*u)
               for i,(u,v) in enumerate(fq) if i>0]
    need(max(ratios[d])==ratios[d][0])
    need(Q(b['C'])-Q(1,1000) < ratios[d][0] < Q(b['C']))
print(json.dumps({'signless_determinants':incidence, 'tightest_degree':1,
                  'ratios':ratios},sort_keys=True,default=str))
