import sys; sys.path.insert(0,'../explore')
from ce import *
import itertools, math
# partition vectors by (left port state, right port state) with multi-port units via direct enumeration of small 4-regular pieces
O,In=(2926,5123),(1458,2187)  # y out / y in for D,I (common scale 8 removed)
# connector K (8 vertices, two ports) as operator on vector (out,in) of the attached thing -> vector of its far port vertex (out,in)
def Kvec(v):
    o,i=v; g=G(); a,b=K(g); n=len(g.adj); N=[sum(1<<u for u in x) for x in g.adj]
    r=[0,0]
    for S in range(1<<n):
        if all(not(S>>t&1 and N[t]&S) for t in range(n)):
            r[S>>b&1]+= o if S>>a&1 else o+i
    return tuple(r)
KM=None
def lam(v,b):
    # K4 unit with two arms v, backbone edges carrying b copies of K
    o,i=v;C=o+i
    M=[[2*C*C+2*o*C, C*C],[C*C+2*o*C, C*C]]   # row: prev state out/in; col: new q out/in
    # include K^b : prev q vector -> through K : new "port" vector
    if b:
        r0=Kvec((1,0)); r1=Kvec((0,1))
        P=[list(r0),list(r1)]
        for _ in range(b): M=[[sum(P[x][k]*M[k][y] for k in (0,1)) for y in (0,1)] for x in (0,1)]
    tr=M[0][0]+M[1][1];d=M[0][0]*M[1][1]-M[0][1]*M[1][0]
    return (tr+math.sqrt(tr*tr-4*d))/2,M
for a in range(3):
    vD=(O[0],In[0]);vI=(O[1],In[1])
    for _ in range(a): vD=Kvec(vD);vI=Kvec(vI)
    for b in range(3):
        lD,MD=lam(vD,b);lI,MI=lam(vI,b)
        print('arm K^',a,'backbone K^',b,'unit size',2*(27+8*a)+4+8*b,'Phi factor per unit',(lD/lI)**2*8, MD if a+b<2 else '', MI if a+b<2 else '')
