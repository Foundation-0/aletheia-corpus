from fractions import Fraction as F
import itertools
def mul(x,y): return (x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]-x[1]*y[1])
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def conj(x): return (x[0]-x[1],-x[1])
def w(k): return [(F(1),F(0)),(F(0),F(1)),(F(-1),F(-1))][k%3]
Z0=(F(0),F(0))
def mm(A,B): 
    R=[[Z0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            for k in range(3): R[i][j]=add(R[i][j],mul(A[i][k],B[k][j]))
    return R
def dag(A): return [[conj(A[j][i]) for j in range(3)] for i in range(3)]
def sc(c,A): return [[(c*x[0],c*x[1]) for x in r] for r in A]
def tr(A): return add(add(A[0][0],A[1][1]),A[2][2])
def X(): return [[w(0) if i==(j+1)%3 else Z0 for j in range(3)] for i in range(3)]
def diag(e): return [[w(e[i]) if i==j else Z0 for j in range(3)] for i in range(3)]
Z=diag([0,1,2]);S=diag([0,0,1]);Fo=[[w(j*k) for k in range(3)] for j in range(3)]
def Am(q,p): return [[w(p*(y-x)) if (x+y-2*q)%3==0 else Z0 for x in range(3)] for y in range(3)]
def D(q,p): return [[mul(w(q*p),w(p*y)) if (y-x-q)%3==0 else Z0 for x in range(3)] for y in range(3)]
P=[[w(0) if (x+y)%3==0 else Z0 for x in range(3)] for y in range(3)]
pts=list(itertools.product(range(3),repeat=2))
for u in pts: assert mm(mm(D(*u),P),dag(D(*u)))==Am(*u)
for name,U,s in [("X",X(),F(1)),("Z",Z,F(1)),("S",S,F(1)),("F",Fo,F(1,3))]:
    m={}
    for u in pts:
        M=sc(s,mm(mm(dag(U),Am(*u)),U))
        m[u]=[v for v in pts if Am(*v)==M]
    print(name,{k:v[0] for k,v in m.items()})
def Wg(r): return {u:tuple(x/3 for x in tr(mm(Am(*u),r))) for u in pts}
def pure(v,n): return [[mul(a,conj(b)) if 0 else tuple(t/n for t in mul(a,conj(b))) for b in v] for a in v]
for m in range(4):
    for k in range(3):
        v=[w(m*x*(x-1)//2+k*x) for x in range(3)] if m<3 else [w(0) if x==k else Z0 for x in range(3)]
        W=Wg(pure(v,F(3) if m<3 else F(1)))
        sup=[u for u in pts if W[u]==(F(1,3),0)]
        pred=[u for u in pts if ((u[1]-m*(u[0]+1)-k)%3==0 if m<3 else u[0]==k)]
        print(m,k,sup,sup==pred,all(W[u]==Z0 for u in pts if u not in sup))
r=lambda *a:[(F(x),F(0)) for x in a]
for n,v,d in [("S",r(0,1,-1),2),("N",r(-1,2,-1),6),("diag",r(1,1,-1),3)]:
    W=Wg(pure(v,F(d)));print(n,{u:str(W[u][0]) for u in pts},sum(abs(x[0]) for x in W.values()),[x[1] for x in W.values() if x[1]])
