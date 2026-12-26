"""LPI-344. Isolated standard-library checks, integer and rational arithmetic.
Run CUDA_VISIBLE_DEVICES="" python3 -I -B verify_eim1_astra_stage1b.py
No study code imported. Failure raises even with optimization enabled.
"""
import ast
import base64
import json
import os
import random
import re
import struct
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product, permutations
from math import comb, gcd, isqrt, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPRINT = HERE.parent
PORTAL = (SPRINT / 'eim1_portal_raw.md').read_text(encoding='utf8').splitlines()


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def xor_rank(cols):
    pivots = {}
    for x in cols:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def check_vow():
    # Direct systematic encoding by exhaustive search, including the printed symbols.
    rows = [sum(1 << (j-1) for j in r) for r in ((1,3,4,5),(2,4,5,6),(3,5,6,7))]
    code = [x for x in range(128) if all((x&r).bit_count()%2 == 0 for r in rows)]
    flips = [1 << i for i in range(7)]
    labels = {x^b:(x,i) for x in code for i,b in enumerate(flips)}
    require(len(labels)==112 and len(set(code)|set(labels))==128, 'perfect tiling')
    for y,(x,i) in labels.items():
        dest = [labels[y^b] for b in flips if y^b in labels]
        require(sorted(j for z,j in dest if z!=x)==[j for j in range(7) if j!=i], 'six alternatives')
    raw = [re.findall(r"[\w’]+",s) for s in PORTAL[2416:2437] if s.strip()]
    require(list(map(len,raw))==[7]*11, 'vow rows')
    posted = [sum((word[0].upper()=='Y') << i for i,word in enumerate(line)) for line in raw]
    book = {sum((bit=='Y') << j for j,bit in enumerate(bits)):ch
            for ch,bits in re.findall(r'([A-Z]) ([EY]{4})',' '.join(PORTAL[2340:2364]))}
    require(''.join(book[labels[y][0]%16] for y in posted)=='IDOOURSLEAR', 'data word')
    dig = [labels[y][1] for y in posted]
    N = 28**6
    val = sum(v*7**i for i,v in enumerate(reversed(dig)))
    require(val==422106915 and ''.join('ABCDEFGHIJKLMNOPQRSTUVWXYZ .'[val//28**i%28]
                for i in reversed(range(6)))=='YOURS.', 'radix')
    local = outer = 0
    for i in range(11):
        for b in flips:
            z=posted[i]^b
            if z not in labels:
                local+=1
            elif val+(labels[z][1]-dig[i])*7**(10-i)>=N:
                outer+=1
    require((local,outer)==(11,7),'posted outer check')
    # Count by changing from digit a to b>a in the single incomplete block.
    def leakage(n,l,q):
        out=[]
        for i in range(l):
            f=q**i
            r=n%(f*q)
            lost=0
            for a,b in combinations(range(q),2):
                lost+=max(0,min(f,r-a*f)-max(0,r-b*f))
            out.append(lost)
        return out
    lost=leakage(N,11,7)
    require(F(sum(lost)+11*N,77*N)==F(2185,9856), 'uniform outer check')
    def bound(q,l,m):
        t,r=divmod(m,q**(l-1))
        return l*(q**(l-1)*comb(t,2)+r*t)
    require(1-F(2*bound(7,11,N),77*N)==F(12641,14336),'balanced outer check')
    rng=random.Random(344)
    for q,l in [(2,3),(3,2),(4,2),(7,2),(3,3)]:
        pts=list(product(range(q),repeat=l))
        def edges(P):
            return sum(sum(a!=b for a,b in zip(x,y))==1 for x,y in combinations(P,2))
        order=sorted(pts,key=lambda v:sum(v)%q)
        for m in range(1,len(pts)+1):
            lo=bound(q,l,m)
            require(edges(order[:m])==lo<=edges(rng.sample(pts,m)), 'balanced and matched subset')
            require(sum(leakage(m,l,q))==m*l*(q-1)-2*edges(pts[:m]), 'range boundary')
            if len(pts)<=9:
                require(min(map(edges,combinations(pts,m)))==lo,'exhaustive outer optimum')
    # Arbitrary common masks, tested on nonperfect shortened examples.
    for C,n in [([0,7,25,30],5),([0,7],4),([0,15],4),(code,7)]:
        X=range(n)
        for m in range(1,n+1):
            for S in combinations(X,m):
                words={x^(1<<i) for i in S for x in C}
                arcs=sum((y^(1<<i)) in words for y in words for i in X)
                predicted=sum(2*comb(sum(t>>i&1 for i in S),2)
                              for x,z in combinations(C,2) if (t:=x^z).bit_count()==3)
                require(len(words)==m*len(C) and arcs==2*predicted,'distance-three graph')
    # Exact optimum on truncated small balls by independent induced-edge DP.
    for n,t in [(4,2),(4,3),(3,3)]:
        ball=[x for x in range(1,2**n) if x.bit_count()<=t]
        adj=[sum(1<<j for j,y in enumerate(ball) if (x^y).bit_count()==1) for x in ball]
        edge=[0]*(1<<len(ball))
        best=[10**6]*(1+len(ball))
        for m in range(len(edge)):
            if m:
                v=m&-m
                edge[m]=edge[m-v]+(m&adj[v.bit_length()-1]).bit_count()
            k=m.bit_count()
            best[k]=min(best[k],edge[m])
        if t==3:
            require(all(v==n*max(0,k-n-comb(n,3)) for k,v in enumerate(best)), 'Lear ball tradeoff')
    require(sum(comb(64,k) for k in (1,2,3))==43744 and 64+comb(64,3)==41728, 'mask counts')
    print('vow local=11/77 posted=18/77 lex=2185/9856 optimum=12641/14336 leakage=',lost)
