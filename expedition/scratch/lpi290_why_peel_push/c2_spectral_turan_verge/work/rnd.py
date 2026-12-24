# round float optima to small integer vectors; ratio over Z
import re,sys
from fractions import Fraction as Q
def rows(fn):
    L=open(fn).read().split("\n");adj=None
    for l in L:
        m=re.search(r"adj ([\d ]+)",l)
        if m:adj=[int(z) for z in m.group(1).split()]
        m=re.search(r"X (.*)",l)
        if m:yield adj,[float(z) for z in m.group(1).split()]
def ratio(adj,X):
    N=D=0
    for i in range(len(X)):
        for j in range(len(X)):
            p=sum(a*b for a,b in zip(X[i],X[j]));D+=p*p
            if p>0 and adj[i]>>j&1:N+=p*p
    return Q(N,D)
for fn,k,d,w in(("v9.log",1,3,3),("np9.log",0,3,3),("np10.log",0,3,3),("w3n10.log",0,3,3),("w4_14_d3.log",0,3,4),("sa4_13.log",0,4,4)):
    try: adj,x=list(rows(fn))[k]
    except Exception as e: print(fn,e);continue
    n=len(adj);M=max(map(abs,x));t=1-Q(1,w);first=None
    for s in list(range(2,60))+[80,100,200,400,1000]:
        X=[[round(s*x[i*d+c]/M) for c in range(d)] for i in range(n)]
        r=ratio(adj,X) if any(map(any,X)) else 0
        G=[sum(a*b for a,b in zip(u,v)) for u in X for v in X]
        if r>t and (first is None or s in(100,400,1000)):
            first=s;print(fn,"n",n,"scale",s,r,float(r),"minGram",min(G),"adj",adj,"X",X)
