"""Levi E7 matrices based at a lowest vector. Internal weights omit the E8 central twist."""
from lie import *
from fractions import Fraction
roots=tuple(tuple(2 if i==j else -1 if j in adj[i] else 0 for j in V) for i in V)
f=adj[p][0]
D=sub(O,roots[p]); F=twist(D,1)
def cut(x):return twist(x,-x[p])
def neg(x):return tuple(-a for a in x)
def plus(x,y,c=1):
    for j,a in y.items():
        z=x.get(j,0)+a*c
        if z:x[j]=z
        elif j in x:del x[j]
    return x
def scale(x,c):return {j:a*c for j,a in x.items() if a*c}
def echelon(x,P):
    x=x.copy();a={}
    while x:
        i=min(x)
        if i not in P:break
        a[i]=x[i];plus(x,P[i],-x[i])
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
def mult(M,u):
    z={}
    for j,a in u.items():plus(z,M[j],a)
    return z
assert n==8 and __debug__
# Twice the inverse E7 Cartan matrix.
rinv=[
 [4,4,6,8,6,4,2],
 [4,7,8,12,9,6,3],
 [6,8,12,16,12,8,4],
 [8,12,16,24,18,12,6],
 [6,9,12,18,15,10,5],
 [4,6,8,12,10,8,4],
 [2,3,4,6,5,4,3]]
assert all(dot(rinv[i],roots[j])==2*(i==j) for i in L for j in L)
def rtcoords(x):return tuple(dot(v,x) for v in rinv)
class Model:
 def __init__(self,x):
    self.x=x
    self.down={}; self.up={}; self.dims={}; self.paths={}
    self.o=neg(x); self.dims[self.o]=1
    for i in L:self.down[i,self.o]=[{}]
 def dim(self,y):
    v=y
    if y in self.dims:return self.dims[y]
    while any(v[i]<0 for i in L):v=sr(v,next(i for i in L if v[i]<0))
    if min(rtcoords(sub(self.x,v)))<0:self.dims[y]=0;return 0
    c=rtcoords(add(y,self.x))
    if min(c)<0 or any(z%2 for z in c):self.dims[y]=0;return 0
    S={};P={};J={};T=[[] for _ in L];A=[]
    for j in L:self.dim(cut(sub(y,roots[j])))
    for i in L:
        if not c[i]:continue
        z=cut(sub(y,roots[i]));count=self.dim(z)
        if not count:continue
        M=[]
        for a in range(count):
            v={}
            if z[i]:v[i,a]=-z[i]
            for j in L:
                D=self.down[j,z][a]
                if not D:continue
                if not self.dims[cut(sub(y,roots[j]))]:continue
                for k,q in mult(self.up[i,cut(sub(z,roots[j]))],D).items():v[j,k]=v.get((j,k),0)+q
            v={e:u for e,u in v.items() if u}
            r,d=echelon(v,P)
            b={J[k]:u for k,u in d.items()}
            if r:
                k=min(r);t=len(J);s=r[k]
                P[k]=scale(r,Fraction(1,s));J[k]=t
                A.append((z,i,a,s,b.copy()));b[t]=s
                for H in T:H.append({})
                for (j,h),l in P[k].items():T[j][t][h]=l
            M.append(b)
        self.up[i,z]=M
    for i in L:self.down[i,y]=T[i]
    self.paths[y]=A
    self.dims[y]=len(A)
    return len(A)
 def E(self,i,y,u):
    a=cut(add(y,roots[i]))
    if self.dim(a)==0:return {}
    return mult(self.up[i,y],u)
 def highest(self,x,z):
    y=sub(z,x)
    m=self.dim(y)
    C=defaultdict(dict)
    for t in range(m):
        for j in L:
            v=y;g={t:1}
            for s in range(x[j]+1):
                g=self.E(j,v,g);v=cut(add(v,roots[j]))
                if not g:break
            for r,a in g.items():C[j,r][t]=a
    return list(kernel(C.values(),range(m)))
@cache
def model(x):return Model(x)
class Operator:
 def __init__(self,x,y,z,v):
    self.x=x;self.y=y;self.z=z;self.values={(neg(x),0):v}
 def col(self,mu,t):
    if (mu,t) in self.values:return self.values[mu,t]
    Y=model(self.y);target=add(mu,self.z)
    if not Y.dim(target):return {}
    prev,i,a,s,b=model(self.x).paths[mu][t]
    u=self.col(prev,a)
    res=Y.E(i,add(prev,self.z),u) if u else {}
    for j,c in b.items():plus(res,self.col(mu,j),-c)
    self.values[mu,t]=scale(res,Fraction(1,s))
    return self.values[mu,t]
 def apply(self,mu,g):
    v={}
    for i,a in g.items():plus(v,self.col(mu,i),a)
    return add(mu,self.z),v
@cache
def highs(x,y,z):
    if x==y and z==O:
        class Identity:
            def apply(self,mu,g):return mu,g
        return (Identity(),)
    return tuple(Operator(x,y,z,v) for v in model(y).highest(x,z))
P=w(7)
@cache
def N(x,y):
    a,=highs(x,y,P);return a
def val(x,I):
    mu=neg(x);v={0:1}
    for s in I:
        if isinstance(s,int):
            v=mult(model(x).down[s,mu],v)
            mu=cut(sub(mu,roots[s]))
        else:
            x=s.y;mu,v=s.apply(mu,v)
        if not v:break
    return v
@cache
def ser(x,y,z):
    if cut(z) not in {cut(k) for k in mul(x,w(6))}:return {}
    a,b=N(x,y),N(y,z)
    return plus(val(x,[a,b,f]),val(x,[a,f,b]),-2)
