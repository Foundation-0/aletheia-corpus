from fractions import Fraction as F
import itertools,sys
from wallA import chiral, det3
def cof(T):
    a,b,c,d=T
    D=[det3(b,c,d),-det3(a,c,d),det3(a,b,d),-det3(a,b,c)]
    s=1 if D[3]>0 else -1
    return [s*x for x in D]
def solve(T,w):
    # barycentric beta: w = sum beta_i v_i, sum beta = 1
    import fractions
    M=[[T[j][i] for j in range(4)] for i in range(3)]+[[1,1,1,1]]
    rhs=list(w)+[1]
    # gaussian elimination
    A=[[F(x) for x in row]+[F(r)] for row,r in zip(M,rhs)]
    n=4
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]!=0); A[c],A[p]=A[p],A[c]
        for r in range(n):
            if r!=c and A[r][c]!=0:
                f=A[r][c]/A[c][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[i][n]/A[i][i] for i in range(n)]
m1,m2,m3=map(int,sys.argv[1:4]); C=8*m1*m2*m3+(2*m1-1)*(2*m2-1)*(2*m3-1)
for T in chiral(m1,m2,m3)[:2]:
    D=cof(T); assert sum(D)==C
    delta=[F(x,C) for x in D]
    B=[(x,y,z) for x in range(-m1,m1+1) for y in range(-m2,m2+1) for z in range(-m3,m3+1) if (x,y,z)!=(0,0,0) and (x,y,z) not in T]
    print("T",T,"D",D)
    for w in B:
        beta=solve(T,w)
        for t in range(1,C):
            e=[t*b+dl for b,dl in zip(beta,delta)]
            if all(x.denominator==1 for x in e) and all(x<Di for x,Di in zip(e,D)):
                print(" cand w",w,"t",t,"e",[int(x) for x in e])
