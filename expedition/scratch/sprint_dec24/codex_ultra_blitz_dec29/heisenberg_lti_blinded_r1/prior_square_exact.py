"""Reconstruct the six isotropic square rows of 10.5281/zenodo.25563872,
Table 1, Theorem 2(iii), Appendix A(4). Only published weights are inputs.
All exchange weights use hundredths. The energy column uses ten-thousandths.
"""
from collections import Counter
from itertools import combinations
from fractions import Fraction
from hashlib import sha256
from math import comb

rows = ((40,40, 5,25,25,-5714), (50,34, 8,25,25,-5563),
        (60,34, 8,35,15,-5453), (65,34, 8,35,15,-5623),
        (70,34, 8,35,15,-5922), (100,28,11,45,5,-7962))

def prove(ok):
    if not ok:
        raise ArithmeticError("failed exact equality or strict positivity")

def cover(g,a,b,c,d):
    totals=Counter()
    for i,j in combinations(range(9),2):
        u,v=divmod(i,3)
        x,y=divmod(j,3)
        r,s=x-u,y-v
        if max(r,abs(s))>1:
            continue
        weight=(100*(a if 4 in (i,j) else b) if r*s==0
                else g*(c if 4 in (i,j) else d))
        totals[r,s]+=weight
        yield (1<<i)|(1<<j),weight
    prove(totals=={(0,1):10000,(1,0):10000,(1,1):100*g,(1,-1):100*g})

def check(g,a,b,c,d,e):
    bonds=list(cover(g,a,b,c,d))
    states=[s for s in range(512) if s.bit_count()==5]
    n=len(states)
    prove(n==comb(9,5)==126 and len(bonds)==20)
    ix={s:i for i,s in enumerate(states)}
    # 40000 times (cluster Hamiltonian - e/10000 times identity).
    A=[[0]*n for _ in states]
    for i,s in enumerate(states):
        A[i][i]=-4*e
        for mask,w in bonds:
            if (mask&s).bit_count()==1:
                A[i][i]-=w
                A[i][ix[s^mask]]+=2*w
            else:
                A[i][i]+=w
    prove(all(A[j][i]==A[i][j] for i in range(n) for j in range(i)))
    # Fraction-free leading principal determinants. Check all divisions.
    prev=1
    pivots=[]
    for k in range(n):
        p=A[k][k]
        prove(p>0)
        pivots.append(p)
        for i in range(k+1,n):
            for j in range(i,n):
                num=p*A[i][j]-A[k][i]*A[k][j]
                A[i][j],rem=divmod(num,prev)
                prove(rem==0)
        prev=p
    digest=sha256(''.join(str(z)+'\n' for z in pivots).encode()).hexdigest()
    print("PASS J2",Fraction(g,100),"e/site >=",Fraction(e,10000),
          "cover=(1,1,J2,J2) positive_minors=126/126 sha256="+digest,flush=True)

for row in rows:
    check(*row)
