from fractions import Fraction as Q
from math import lcm
def T(A): return [list(r) for r in zip(*A)] if A else []
def mul(A,B):
    BT=T(B); return [[sum((x*y for x,y in zip(r,c)),Q(0)) for c in BT] for r in A]
def add(A,B,s=1): return [[x+s*y for x,y in zip(a,b)] for a,b in zip(A,B)]
def I(n): return [[Q(int(i==j)) for j in range(n)] for i in range(n)]
def rref(A):
    A=[[Q(x) for x in r] for r in A]; piv=[]; r=0
    if not A: return A,piv
    for c in range(len(A[0])):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; d=A[r][c]; A[r]=[x/d for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[x-f*y for x,y in zip(A[i],A[r])]
        piv.append(c); r+=1
        if r==len(A): break
    return A,piv
def null(A,n):
    R,p=rref(A); out=[]
    for f in [c for c in range(n) if c not in p]:
        v=[Q(0)]*n; v[f]=Q(1)
        for i,c in enumerate(p): v[c]=-R[i][f]
        L=1
        for x in v: L=lcm(L,x.denominator)
        out.append([x*L for x in v])
    return out
def inv(A):
    n=len(A); R,p=rref([list(a)+b for a,b in zip(A,I(n))]); assert p==list(range(n)); return [r[n:] for r in R]
def cert(M):
    n=len(M); N=null(M,n); k=len(N)
    if k:
        B=T(N); C=mul(inv(mul(N,B)),N); P=mul(B,C)
    else: B=[[] for _ in range(n)]; C=[]; P=[[Q(0)]*n for _ in range(n)]
    K=inv(add(M,P)); return k,B,C,K
def lean(A):
    L=1
    for r in A:
        for x in r: L=lcm(L,Q(x).denominator)
    return "(mat %d [%s])"%(L,", ".join("["+", ".join(str(int(x*L)) for x in r)+"]" for r in A))
def lv(v): return "["+", ".join(str(x) if Q(x).denominator==1 else "%d / %d"%(x.numerator,x.denominator) for x in map(Q,v))+"]"
