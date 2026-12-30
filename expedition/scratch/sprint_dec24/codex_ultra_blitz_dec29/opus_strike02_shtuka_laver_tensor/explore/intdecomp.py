import sys, itertools
from fractions import Fraction
sys.path.insert(0,'.')
from laver import laver
L=laver(3); N=8
T=[[[1 if L[p+1][q+1]==r+1 else 0 for r in range(N)] for q in range(N)] for p in range(N)]
def rankQ(M):
    M=[[Fraction(x) for x in row] for row in M]; rk=0; rows=len(M); cols=len(M[0])
    for c in range(cols):
        piv=next((i for i in range(rk,rows) if M[i][c]!=0),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]
        for i in range(rows):
            if i!=rk and M[i][c]!=0:
                f=M[i][c]/M[rk][c]; M[i]=[a-f*b for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
def det(M):
    M=[[Fraction(x) for x in row] for row in M]; n=len(M); d=Fraction(1)
    for c in range(n):
        piv=next((i for i in range(c,n) if M[i][c]!=0),None)
        if piv is None: return 0
        if piv!=c: M[c],M[piv]=M[piv],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]; M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return d
def slices(d):
    out=[]
    for i in range(N):
        if d==0: out.append([[T[i][q][r] for r in range(N)] for q in range(N)])
        if d==1: out.append([[T[p][i][r] for r in range(N)] for p in range(N)])
        if d==2: out.append([[T[p][q][i] for q in range(N)] for p in range(N)])
    return out
for d in range(3):
    S=slices(d)
    elems=[]
    for co in itertools.product((-1,0,1),repeat=N):
        if not any(co): continue
        if next(c for c in co if c)<0: continue
        M=[[sum(c*s[i][j] for c,s in zip(co,S)) for j in range(N)] for i in range(N)]
        elems.append((rankQ(M),sum(map(abs,co)),co))
    elems.sort()
    # greedy min-sum basis, prefer sparse coefficient vectors; then check unimodular
    basis=[];tot=0
    for rk,w,co in elems:
        if rankQ(basis+[list(co)])>len(basis):
            basis.append(list(co)); tot+=rk
            if len(basis)==N: break
    print("dir",d,"Q min-sum",tot,"det",det(basis))
    for b in basis:
        M=[[sum(c*s[i][j] for c,s in zip(b,S)) for j in range(N)] for i in range(N)]
        print("  ",b,"rank",rankQ(M))
