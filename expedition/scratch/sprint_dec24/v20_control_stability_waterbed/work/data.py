from fractions import Fraction as F
from math import gcd
def T(A): return [list(r) for r in zip(*A)]
def mm(A,B): return [[sum((a*b for a,b in zip(r,c)),F(0)) for c in zip(*B)] for r in A]
def sub(A,B): return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def solve(M,b):
    n=len(M); M=[list(map(F,r))+[F(v)] for r,v in zip(M,b)]
    for i in range(n):
        p=next(r for r in range(i,n) if M[r][i]!=0); M[i],M[p]=M[p],M[i]
        M[i]=[v/M[i][i] for v in M[i]]
        for r in range(n):
            if r!=i: f=M[r][i]; M[r]=[a-f*b for a,b in zip(M[r],M[i])]
    return [r[-1] for r in M]
def stein(A,Q=None):
    n=len(A); Q=Q or [[F(int(i==j)) for j in range(n)] for i in range(n)]
    rows=[];rhs=[]
    for i in range(n):
        for j in range(n):
            rows.append([F(int((k,l)==(i,j)))-A[k][i]*A[l][j] for k in range(n) for l in range(n)]); rhs.append(Q[i][j])
    s=solve(rows,rhs); return [s[i*n:i*n+n] for i in range(n)]
def scale(P):
    d=1
    for r in P:
        for v in r: d=d*v.denominator//gcd(d,v.denominator)
    g=0
    for r in P:
        for v in r: g=gcd(g,int(v*d))
    return [[v*d/g for v in r] for r in P]
def show(M): return [[str(v) for v in r] for r in M]
if __name__=="__main__":
    A=[[F(0),F(1)],[F(-9,10),F(3,10)]];B=[[F(0)],[F(1)]];K=[[F(0),F(2)]];C=[[F(1),F(0)]];L=[[F(3,10)],[F(-81,100)]]
    cl=sub(A,mm(B,K)); ob=sub(A,mm(L,C))
    print('plant',show(scale(stein(A)))); print('closed',show(cl),show(scale(stein(cl)))); print('obs',show(ob),show(scale(stein(ob))))
    A1=[[F(1,2),F(4,3)],[F(0),F(1,2)]]; A2=T(A1)
    P1=scale(stein(A1));P2=scale(stein(A2)); print('P1',show(P1),show(P2)); print(show(mm(A1,A2)))
    # dwell: best diag forms P=diag(1,q)
    def psd(M): return M[0][0]>=0 and M[1][1]>=0 and M[0][0]*M[1][1]-M[0][1]*M[1][0]>=0
    for q in (4,8,9,16,25,36):
        for r in (F(3,5),F(2,3),F(3,4),F(4,5)):
            P=[[F(1),F(0)],[F(0),F(q)]]
            if psd(sub([[r*v for v in w] for w in P],mm(mm(T(A1),P),A1))):
                T_=1
                while q*r**T_>=1: T_+=1
                print('dwell q',q,'r',r,'T',T_)
