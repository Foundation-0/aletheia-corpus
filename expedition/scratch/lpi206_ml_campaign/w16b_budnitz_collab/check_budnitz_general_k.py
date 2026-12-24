#!/usr/bin/env python3
"""Recompute Schur complements and inertias over Q; deterministic JSON on stdout."""
from fractions import Fraction as F
from itertools import combinations
import json
import runpy
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path

source = Path(__file__).resolve().parent.parent / 'w15b3_work/test_budnitz_inertia_exact.py'
with redirect_stdout(StringIO()):
    inertia = runpy.run_path(str(source))['inertia']

def perfect_matching(vertices):
    # For odd cardinality, try each unmatched vertex. The first solution is canonical.
    def solve(vs):
        if not vs:
            return []
        a=vs[0]
        for i in range(1,len(vs)):
            b=vs[i]
            if set(a).isdisjoint(b):
                tail=solve(vs[1:i]+vs[i+1:])
                if tail is not None:
                    return [(a,b)]+tail
        return None
    for i in range(len(vertices) if len(vertices)%2 else 1):
        vs=vertices[:i]+vertices[i+1:] if len(vertices)%2 else vertices
        ans=solve(vs)
        if ans is not None:
            return ans
    raise RuntimeError('Could not construct a maximum-cardinality matching')

def check(k, omitted, edges, label):
    pairs=[p for p in combinations(range(1,k+1),2) if p != omitted]
    removed={frozenset(e) for e in edges}
    if len(removed)!=len(edges) or any(len(e)!=2 or not set(*tuple(e)[:1]).isdisjoint(tuple(e)[1]) or not all(p in pairs for p in e) for e in removed):
        raise ValueError('invalid deletion')
    m=len(pairs); n=k+m
    M=[[F(0) for _ in range(n)] for _ in range(n)]
    for i,j in combinations(range(k),2): M[i][j]=M[j][i]=F(1)
    for j,p in enumerate(pairs):
        for i in p: M[i-1][k+j]=M[k+j][i-1]=F(1)
    for i,j in combinations(range(m),2):
        if set(pairs[i]).isdisjoint(pairs[j]) and frozenset((pairs[i],pairs[j])) not in removed: M[k+i][k+j]=M[k+j][k+i]=F(1)
    S=[]
    for i in range(m):
        row=[]
        for j in range(m):
            correction=sum(M[k+i][a]*(F(1,k-1)-F(a==b))*M[b][k+j] for a in range(k) for b in range(k))
            val=M[k+i][k+j]-correction
            expected=F(i==j)-F(frozenset((pairs[i],pairs[j])) in removed)+F(k-5,k-1)
            if val != expected: raise RuntimeError('Schur mismatch')
            row.append(val)
        S.append(row)
    point=inertia([row[:k] for row in M[:k]])
    s=inertia(S); whole=inertia(M)
    if whole != tuple(x+y for x,y in zip(point,s)): raise RuntimeError('inertia additivity mismatch')
    matching = len({v for e in edges for v in e}) == 2*len(edges)
    if matching:
        z=max(0,len(edges)-1) if k>5 else len(edges)
        if s != (m-z,z,0): raise RuntimeError('matching inertia mismatch')
    witness=None
    if label=='degree2_path':
        if s[2]<1: raise RuntimeError('negative inertia missing')
        v=[F(0)]*m
        for pair,weight in [((1,2),3),((3,4),2),((3,5),2)]: v[pairs.index(pair)]=F(weight)
        isolates=[i for i,p in enumerate(pairs) if p not in {(1,2),(3,4),(3,5)}]
        count=0 if k==5 else 3 if k==6 else 6
        for i in isolates[:count]: v[i]=F(-1)
        value=sum(v[i]*S[i][j]*v[j] for i in range(m) for j in range(m))
        if value>=0: raise RuntimeError('rational negative witness failed')
        witness={'nonzero':[[list(pairs[i]),str(v[i])] for i in range(m) if v[i]],'quadratic_value':str(value)}
    return {'k':k,'case':label,'retained_pairs':m,'deletions':len(edges),'schur_inertia':s,'graph_inertia':whole,'equality':2*whole[0]==whole[2]*(whole[2]+1),'schur_formula':'PASS','inertia_additivity':'PASS','negative_witness':witness}

out=[]
for k in range(5,9):
    pairs=list(combinations(range(1,k+1),2)); match=perfect_matching(pairs)
    e1=((1,2),(3,4)); e2=((1,3),(2,4))
    path=[((1,2),(3,4)),((1,2),(3,5))]
    cases=[('full_empty',None,[]),('full_one',None,[e1]),('full_two',None,[e1,e2]),('full_maximum',None,match),('omit_one_empty',pairs[-1],[]),('omit_one_one',pairs[-1],[e1]),('degree2_path',None,path)]
    out.extend(check(k,omit,edges,label) for label,omit,edges in cases)
print(json.dumps({'inertia_order':'positive,zero,negative','results':out},indent=2,sort_keys=True))
