from fractions import Fraction as F
from itertools import combinations, product
def solve(n,lines,b,on,p):
    # returns v with v[n-1]=0 or None
    A=[[F(0)]*(n+1) for _ in range(n)]
    for e,(s,t) in enumerate(lines):
        if not on[e]: continue
        A[s][s]+=b[e];A[t][t]+=b[e];A[s][t]-=b[e];A[t][s]-=b[e]
    for i in range(n):A[i][n]=F(p[i])
    piv=[];r=0
    for c in range(n):
        k=next((i for i in range(r,n) if A[i][c]!=0),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        d=A[r][c];A[r]=[x/d for x in A[r]]
        for i in range(n):
            if i!=r and A[i][c]!=0:
                m=A[i][c];A[i]=[x-m*y for x,y in zip(A[i],A[r])]
        piv.append(c);r+=1
    if any(A[i][n]!=0 for i in range(r,n)): return None
    v=[F(0)]*n
    for i,c in enumerate(piv): v[c]=A[i][n]
    return v
def flows(lines,b,on,v): return [b[e]*(v[s]-v[t]) if on[e] else F(0) for e,(s,t) in enumerate(lines)]
def cascade(n,lines,b,C,p,l):
    on=[True]*len(lines); v=solve(n,lines,b,on,p); f=flows(lines,b,on,v)
    if any(abs(x)>=c for x,c in zip(f,C)): return None
    on[l]=False; tr=[]
    while True:
        v=solve(n,lines,b,on,p)
        if v is None: return tr,True,on
        f=flows(lines,b,on,v)
        o=[e for e in range(len(lines)) if on[e] and abs(f[e])>C[e]]
        if not o: return tr,False,on
        tr.append(o)
        for e in o: on[e]=False
if __name__=="__main__":
    n=5
    allp=[(i,j) for i in range(n) for j in range(i+1,n)]
    best=[]
    for m in (6,7):
      for lines in combinations(allp,m):
        for p in [(3,0,0,0,-3),(4,0,-1,0,-3),(4,-1,0,0,-3),(5,-1,-1,0,-3),(4,-1,-1,-1,-1)]:
            b=[F(1)]*m; on=[True]*m
            v=solve(n,lines,b,on,p)
            if v is None: continue
            f=flows(lines,b,on,v)
            if any(x==0 for x in f): continue
            for cap in (2,3):
                C=[F(cap)]*m
                for l in range(m):
                    r=cascade(n,lines,b,C,p,l)
                    if r and r[1] and all(len(o)==1 for o in r[0]) and len(r[0])>=2:
                        den=max(x.denominator for x in f)
                        best.append((-len(r[0]),den,lines,p,cap,l,r[0],[str(x) for x in f]))
    best.sort()
    print(len(best))
    for x in best[:12]: print(x)
