import sys
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from xlp import solve, kraw
from fractions import Fraction as F
q=4
def delsarte_rows(n,k,xs,K,M,selforth=False,shift=None):
    rows=[]
    idx={x:i for i,x in enumerate(xs)}
    rows.append(({i:1 for i in range(len(xs))},'=',M-1))
    for j in range(1,n+1):
        a={i:K[j][x] for i,x in enumerate(xs)}
        if selforth and j in idx:   # B_j >= A_j  : sum A_x K_j(x) + K_j(0) >= M A_j
            a[idx[j]]=a.get(idx[j],0)-M
        rows.append((a,'>=',-K[j][0]))
    return rows
def run(n,k,d):
    M=q**k; K=kraw(q,n)
    print(f"== [{n},{k},{d}]_4  M=4^{k}")
    xs=list(range(d,n+1))
    st,_=solve(len(xs),delsarte_rows(n,k,xs,K,M)); print(" plain Delsarte:",st)
    # rank>=2 (2D cut)
    r=delsarte_rows(n,k,xs,K,M)
    r.append(({i:1 for i,x in enumerate(xs) if x%2==0},'<=',5*M//8-1))
    r.append(({i:1 for i,x in enumerate(xs) if x%2==1},'<=',5*M//8-4))
    st,_=solve(len(xs),r); print(" rank>=2 branch (2D cut):",st)
    # rank==1: N0 = M/4-1, N1=3M/4
    r=delsarte_rows(n,k,xs,K,M)
    r.append(({i:1 for i,x in enumerate(xs) if x%2==0},'=',M//4-1))
    st,_=solve(len(xs),r); print(" rank==1 branch (N0=M/4-1,N1=3M/4):",st)
    # rank==0: even only, selforth, d'=d+1 (d odd)
    xe=[x for x in range(d+1,n+1) if x%2==0]
    st,_=solve(len(xe),delsarte_rows(n,k,xe,K,M)); print(" rank==0 branch even-only plain:",st)
    st,_=solve(len(xe),delsarte_rows(n,k,xe,K,M,selforth=True)); print(" rank==0 branch even-only + selforth(B_j>=A_j):",st)
    # rank==1: extended even code [n+1,k,>=d+1] Hermitian self-orthogonal
    K1=kraw(q,n+1)
    xe1=[x for x in range(d+1,n+2) if x%2==0]
    st,_=solve(len(xe1),delsarte_rows(n+1,k,xe1,K1,M)); print(" rank==1 extension even [n+1] plain:",st)
    st,_=solve(len(xe1),delsarte_rows(n+1,k,xe1,K1,M,selforth=True)); print(" rank==1 extension even [n+1] + selforth:",st)
for (n,k,d) in [(116,7,83),(98,16,61)]:
    run(n,k,d); sys.stdout.flush()
