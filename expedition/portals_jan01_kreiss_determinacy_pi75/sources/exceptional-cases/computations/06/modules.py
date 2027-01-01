"""Exact modules. Sparse matrices use (output,input) keys."""
from lie import *
from fractions import Fraction
assert n in (6,7,8)
roots=tuple(tuple(2 if i==j else -1 if j in adj[i] else 0 for j in V) for i in V)
f=adj[p][0]
D=sub(O,roots[p])
F=twist(D,1)

def plus(x,y,c=1):
    for j,a in y.items():
        z=x.get(j,0)+a*c
        if z:x[j]=z
        elif j in x:del x[j]
    return x

def scale(x,c):
    return {j:a*c for j,a in x.items() if a*c}

def split(x):
    rows=defaultdict(dict)
    for (i,j),a in x.items(): rows[i][j]=a
    return rows

def echelon(x,P):
    # x = sum(a[j] P[j]) + residual
    x=x.copy()
    a={}
    while x:
        i=min(x)
        if i not in P:break
        a[i]=x[i]
        plus(x,P[i],-x[i])
    return x,a

def kernel(rows,columns):
    P={}
    for row in rows:
        r,_=echelon(row,P)
        if r:
            i=min(r); P[i]=scale(r,Fraction(1,r[i]))
    for j in sorted(set(columns)-set(P)):
        v={j:1}
        for i in sorted(P,reverse=True):
            c=-sum(z*v.get(k,0) for k,z in P[i].items())
            if c:v[i]=c
        yield v

class Simple:
    def __init__(self,x):
        self.x=x
        self.weights=[x]
        self.bywt=defaultdict(list)
        self.bywt[x].append(0)
        E=[{}] # output indexed by positive operator and basis index
        P={}
        J={}
        lower=[{} for _ in V]
        for u,mu in enumerate(self.weights):
            EU=split(E[u])
            for i in L:
                z={}
                if mu[i]:z[i,u]=mu[i]
                for j,T in EU.items():
                    for a,c in T.items():
                        for b,v in lower[i][a].items():
                            z[j,b]=z.get((j,b),0)+v*c
                            if not z[j,b]:del z[j,b]
                r,a=echelon(z,P)
                b={J[k]:v for k,v in a.items()}
                if r:
                    k=min(r); v=len(E)
                    P[k]=scale(r,Fraction(1,r[k]))
                    E.append(P[k]); J[k]=v
                    b[v]=r[k]
                    y=sub(mu,roots[i])
                    self.weights.append(y)
                    self.bywt[y].append(v)
                lower[i][u]=b
        assert len(E)==dim(x),(x,len(E),dim(x))
        self.e=[{} for _ in V]
        self.f=[{} for _ in V]
        for i in L:
            for a,b in lower[i].items():
                for j,c in b.items():self.f[i][j,a]=c
        for a,b in enumerate(E):
            for (i,j),c in b.items():self.e[i][j,a]=c
        self.ew=list(map(split,self.e))
        self.et=[split({(b,a):c for (a,b),c in z.items()}) for z in self.e]

@cache
def rep(x):return Simple(x)

@cache
def highest(x,y,z):
    # Unique up to scale highest vector of weight z in Hom(x,y)
    if x==y and z==O:return {(i,i):1 for i in range(dim(x))}
    a,b=rep(x),rep(y)
    cols=[]
    eq=defaultdict(dict)
    for j,mu in enumerate(a.weights):
        for i in b.bywt.get(add(mu,z),()):
            cols.append((i,j))
            for k in L:
                for t,c in b.et[k].get(i,{}).items():eq[k,t,j][i,j]=c
                for t,c in a.ew[k].get(j,{}).items():eq[k,i,t][i,j]=-c
    v,=kernel(eq.values(),cols)
    return v

def prodmat(A,B):
    G=split(B)
    C={}
    for (i,j),x in A.items():
        for k,y in G.get(j,{}).items():
            z=C.get((i,k),0)+x*y
            if z:C[i,k]=z
            elif (i,k) in C:del C[i,k]
    return C

def act(A,M,B):return plus(prodmat(A,M),prodmat(M,B),-1)
def bracket(A,B):return act(A,B,A)
def comm(U,V,i,M):return act(U[i],M,V[i])

def build(name,X,arrows,unknown=()):
    offsets=[]; size=0
    FF=[{} for _ in V]
    for x in X:
        offsets.append(size)
        a=rep(x)
        for i in L:
            for (j,k),c in a.f[i].items():FF[i][j+size,k+size]=c
        size+=dim(x)
    # Choose f_p arrows, imposing ad(f_p)^2 f_j=0.
    # Combine paths of two arrows to solve for one missing coefficient.
    H=[]
    for a,b in arrows:
        H.append({(i+offsets[b],j+offsets[a]):c
                  for (i,j),c in highest(X[a],X[b],D).items()})
    def condition(A):return bracket(A,bracket(A,FF[f]))
    x={}
    for i,a in enumerate(H):
        if i not in unknown:plus(x,a)
    if unknown:
        M=condition(x)
        cols=[M]+[plus(condition(plus(x.copy(),H[i])),M,-1) for i in unknown]
        rows=defaultdict(dict)
        for j,v in enumerate(cols):
            for k,c in v.items():rows[k][j]=c
        v,=kernel(rows.values(),range(len(cols)))
        for j,i in enumerate(unknown,1):
            c=Fraction(v[j],v[0])
            print(name,'diamond',i,c,flush=True)
            plus(x,H[i],c)
    assert not condition(x)
    FF[p]=x
    print(name,size,'ok',flush=True)
    return name,X,offsets,FF

def collections():
    U=[build('O',[O],[])]
    if n==7:
        for i in (7,77,777):
            U.append(build(str(i),[w(i)],[]))
    Z=twist(O,1)
    U.append(build('T',[O,F,Z],[(2,1),(1,0)]))
    if n==7:
        U.append(build('A',[twist(w(2),-1),w(7),twist(w(5),-1),w(2)],[(3,1),(3,2),(1,0),(2,0)],[0]))
    else:
        U.append(build('A',[O,twist(w(1),-1),F,twist(w(2),-1),Z,w(1)],
                       [(4,2),(5,2),(5,3),(2,0),(2,1),(3,1)],[1]))
    U.append(build('C',[O,F,Z,add(F,F),twist(F,1),twist(O,2)],[(5,4),(4,2),(4,3),(2,1),(3,1),(1,0)],[1]))
    return U
if __name__=='__main__':collections()

def cartan(q):
    S=[(b,c) for b in range(q+1) for c in range(q-b+1)]
    X=[twist(tuple(b*u for u in F),c) for b,c in S]
    arrows=[]; unknown=[]
    for i,(b,c) in enumerate(S):
        if b:arrows.append((i,S.index((b-1,c))))
        if c:
            if b:unknown.append(len(arrows))
            arrows.append((i,S.index((b+1,c-1))))
    return build('C'+str(q),X,arrows,unknown)
