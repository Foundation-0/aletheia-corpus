"""Rebuild the two signed column systems and check the advertised minor maps."""
import json
from pathlib import Path
from math import gcd, comb
from itertools import combinations, product
from collections import Counter
from fractions import Fraction as Q

def rank(A):
    basis={}
    for v in A:
        w=list(v)
        for j in range(len(w)):
            if not w[j]: continue
            if j not in basis:
                basis[j]=w
                break
            x=basis[j]
            w=[a*x[j]-b*w[j] for a,b in zip(w,x)]
            g=gcd(*w)
            if g>1: w=[a//g for a in w]
    return len(basis)

def mask(v):
    return sum((a%2)<<i for i,a in enumerate(v))
def reduce2(x,b):
    for p in b:
        x=min(x,x^p)
    return x
def span2(V):
    b=[]
    for x in V:
        y=reduce2(x,b)
        if y: b.append(y)
    return b
def quotient(h,V,key):
    cert=h[key]
    b=span2(V[j] for j in cert['contract'])
    return [reduce2(V[j],b) for j in cert['keep']]

def triples(V):
    return [tuple(I) for I in combinations(range(len(V)),3) if not V[I[0]]^V[I[1]]^V[I[2]]]
def two_side(n,lines):
    # Every state labels each line as all left, all right, or split into 2 whole triples.
    # Rank of the clique on the union of a subset of lines.
    r=[]
    for i in range(1<<len(lines)):
        r.append(len(span2((1<<a)^(1<<b) for j,l in enumerate(lines) if i>>j&1
                           for a,b in combinations(l,2))))
    counts=Counter()
    allmask=len(r)-1
    for a in range(len(r)):
        b=allmask^a
        while True:
            c=allmask^a^b
            if a!=allmask and b!=allmask:
                counts[2*c.bit_count()+r[a]+r[b]-(n-1)]+=1
            if not b: break
            b=(b-1)&(allmask^a)
    assert min(counts)==2 and counts[2]>0
    return sum(counts.values()),counts[2]
for h in json.loads(Path(__file__).with_name('src').joinpath('math0_m1_steiner_hubs.json').read_bytes())['hubs']:
    n,L=h['n'],h['lines']
    assert set(tuple(sorted(p)) for l in L for p in combinations(l,2))==set(combinations(range(n),2))
    assert 3*len(L)==comb(n,2)
    A=[]
    for i,l in enumerate(L):
        for j,(a,b) in enumerate(zip(l,l[1:]+l[:1])):
            v=[0]*(n+2*len(L))
            v[n+2*i:n+2*i+2]=[[1,0],[0,1],[-1,-1]][j]
            A.append(v[:])
            v[a],v[b]=1,-1
            A.append(v)
    assert A==h['columns']
    V=[mask(v) for v in A]
    assert rank(A)==len(span2(V))==h['rank']==n-1+2*len(L)
    C=quotient(h,V,'clique_minor')
    assert C==[V[i]^V[i+1] for i in range(0,len(V),2)] and len(span2(C))==n-1
    D=quotient(h,V,'mstar_k33_minor')
    assert len(span2(D))==4 and len(set(D))==9
    # Compare every subset rank to |X|+r_graph(E-X)-r_graph(E).
    graph=[1<<i | 1<<(3+j) for i,j in product(range(3),repeat=2)]
    for s in range(512):
        assert len(span2(v for j,v in enumerate(D) if s>>j&1))==s.bit_count()+len(span2(v for j,v in enumerate(graph) if not s>>j&1))-5
    autos=h['point_automorphisms']
    lines={frozenset(l) for l in L}
    assert len(set(map(tuple,autos)))==len(autos)
    assert all(sorted(p)==list(range(n)) and {frozenset(p[j] for j in l) for l in L}==lines for p in autos)
    edge_images={frozenset(p[j] for j in L[0][:2]) for p in autos}
    assert len(edge_images)==comb(n,2)
    assert h['swap_lines']==list(range(len(L)))
    assert all(V[i]^V[i+2]^V[i+4]==0 for j in range(0,len(V),6) for i in (j,j+1))
    assert len(triples(V))==2*len(L)
    assert all(len(span2(V[j:j+6]))+len(span2(V[:j]+V[j+6:]))-h['rank']==2 for j in range(0,len(V),6))
    states,exact2=two_side(n,L)
    print('n',n,'columns/rank',len(V),rank(A),'symmetries supplied',len(autos),
          'edge orbit',len(edge_images),'full with swaps',2*len(edge_images),
          'clique rank',len(span2(C)),'dual ranks checked',512,'triple partitions',states,'lambda=2',exact2)
# Independent stress test on a rational parabola, then move the last joint.
for delta in [0,1]:
    pts=[(1000*i,1000*i*i+(i==5)*delta) for i in range(6)]
    R=[]
    for i,j in product(range(3),range(3,6)):
        v=[0]*12
        for t in (0,1):
            v[2*i+t]=pts[i][t]-pts[j][t]
            v[2*j+t]=-v[2*i+t]
        R.append(v)
    assert rank(R)==8+delta
    print('K33 rigidity rank with final y increment',Q(delta,1000),rank(R),'dual rank',len(span2(D)))
# Exclusion recursion using the parity law.
U={1:{0,1}}
for n in (2,4,8,16):
    m=n//2
    def half(s,parity):
        return sum(((s>>(2*i+parity))&1)<<i for i in range(m))
    good=U[m]
    full=(1<<m)-1
    U[n]={s for s in range(1<<n) if any(half(s,b) in (0,full) and half(s,1-b) in good for b in (0,1))}
    count=sum((s&full)|(s>>m) in good and (s&full)&(s>>m) in good and s not in U[n] for s in range(1<<n))
    assert len(U[n])==(2*n*n+4)//3
    print('cyclic',n,'good',len(U[n]),'excluded',count)
