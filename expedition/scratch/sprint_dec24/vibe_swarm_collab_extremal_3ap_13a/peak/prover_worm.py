from fractions import Fraction as Q
from itertools import combinations
n=[(-10000,-846),(-5278,-10000),(-4617,-10000),(-3460,-10000),(-2488,-10000),(10000,3581),(10000,4800),(10000,5086),(10000,6228),(10000,7163),(10000,8976),(10000,9685),(8815,10000),(-10000,1278),(-10000,871)]
h=[348027,249064,232360,206728,188074,178037,151215,148241,147720,150656,216915,248566,297190,376895,358451]
def cr(a,b):return a[0]*b[1]-a[1]*b[0]
def sol(i,j):
 a,b=n[i],n[j]; d=100*cr(a,b)
 return Q(h[i]*b[1]-h[j]*a[1],d), Q(h[j]*a[0]-h[i]*b[0],d)
v=[sol(i-1,i) for i in range(15)]
A=sum(cr(v[i-1],v[i]) for i in range(15))/2
dist=sorted([(sum((a-b)**2 for a,b in zip(v[i],v[j])),i,j) for i,j in combinations(range(15),2)],reverse=True)
D=dist[0][0]
def require(condition):
 if not condition:
  raise ArithmeticError("worm certificate failed")
require(all(cr(n[i-1],n[i])>0 for i in range(15)))
require(all(cr(n[i],n[j])!=0 for i,j in combinations(range(15),2)))
require(all(100*(x*r+y*s)<=z for x,y in v for (r,s),z in zip(n,h)))
require(len(set(v))==15 and dist[0][1:]==(5,13))
require(A==Q(400153406513840912839222123417480227919648560858813521,1617896104418218582422709600751059989045751929900000000))
require(A/D<Q('0.24732'))
def seg(a,t):
 t=Q(t,1000000)
 return (Q(a,10000000)*(1-t*t)/(1+t*t),Q(a,10000000)*2*t/(1+t*t))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def diff(x,y):return (x[0]-y[0],x[1]-y[1])
def norm(x):return x[0]**2+x[1]**2
def solve(a,b,c,d):
 w=[(Q(0),Q(0))]
 for s in (seg(a,c),seg(10000000-a-b,0),seg(b,d)):
  w.append(add(w[-1],s))
 pts=set()
 owners={}
 count=0
 for i,j,k in combinations(range(15),3):
  u,r,s=cr(n[j],n[k]),cr(n[k],n[i]),cr(n[i],n[j])
  if min(u,r,s)<=0:continue
  count+=1
  den=u*h[i]+r*h[j]+s*h[k]
  def term(i,u,x):
   return (100*u*(n[i][0]*x[0]+n[i][1]*x[1])/den,100*u*cr(x,n[i])/den)
  for x in w:
   for y in w:
    z=add(term(i,u,x),term(j,r,y))
    for t in w:
     point=add(z,term(k,s,t))
     pts.add(point)
     owners.setdefault(point,set()).add((i,j,k))
 def half(pts):
  z=[]
  for p in pts:
   while len(z)>1 and cr(diff(z[-1],z[-2]),diff(p,z[-2]))<=0:z.pop()
   z.append(p)
  return z[:-1]
 ps=sorted(pts)
 H=half(ps)+half(reversed(ps))
 vals=[]
 for i,p in enumerate(H):
  z=H[i-1]
  if cr(z,p)<=0:raise ValueError
  vals.append(cr(z,p)**2/norm(diff(p,z)))
 v=min(vals)
 require((count,len(pts),len(H))==(96,4609,34))
 require(all(cr(diff(p,H[i-1]),diff(x,H[i-1]))>=0 for i,p in enumerate(H) for x in pts))
 require(A*v*10**14//1==24732437892449 and A*v>Q('0.24732437892449'))
 require(v*10**14//1==99997936460339)
 print("B area",A,"diameter squared",D)
 print("B circuits",count,"distinct points",len(pts),"hull",len(H),"edge comparisons",len(pts)*len(H))
 print("B optimum scale squared",v,"area",A*v)
 active=sorted({min(owners[x]) for x in H})
 require(len(active)==14 and all(5 not in triple for triple in active))
 print("B active triples (zero based)",len(active),active)
 print("B PASS")
if __name__=='__main__':
 solve(1147832,1147832,-681096,-681096)

# A small certificate for the refined worm, with the older one as a control.
# At (a,t) all vertices are affine in a.  Keep their exact a-derivatives.
from itertools import product

def compact(a, t, old):
    require(0 < 2*a < 1 and -1 < t < 0)
    unit = ((1-t*t)/(1+t*t), 2*t/(1+t*t))
    require(norm(unit) == 1)
    def scale(k, x):
        return k*x[0], k*x[1]
    one = (Q(1), Q(0))
    zero = (Q(0), Q(0))
    dx = [zero, unit, diff(unit,scale(2,one)), scale(2,diff(unit,one))]
    x = [add(x0,scale(a,d)) for x0,d in zip([zero,zero,one,one],dx)]
    require(add(x[0],x[3]) == add(x[1],x[2]))
    def project(triple, vertices, inputs=x):
        out, den = zero, 0
        for pos,i in enumerate(triple):
            c = cr(n[triple[pos-2]],n[triple[pos-1]])
            require(c > 0)
            v = inputs[vertices[pos]]
            den += h[i]*c
            out = add(out,scale(100*c,(sum(r*s for r,s in zip(n[i],v)),cr(v,n[i]))))
        return scale(Q(1,den),out)
    pi = ((4,12,14),(3,0,1))
    qi = ((4,6,14),(3,2,1))
    ri = ((4,6,14),(1,2,0))
    p,q,r = [project(*i) for i in (pi,qi,ri)]
    en = diff(q,p)
    value = cr(p,q)**2/norm(en)
    six = [p,q,r]+[scale(-1,v) for v in (p,q,r)]
    for i,u in enumerate(six):
        z = six[(i+1)%6]
        require(cr(u,z)>0)
        gap = cr(u,z)**2 - value*norm(diff(u,z))
        require(gap==0 if i%3==0 else gap>0)
    # Check perpendicular foot internal, to prove all four normals essential.
    foot = -sum(x0*y0 for x0,y0 in zip(p,en))/norm(en)
    require(0 < foot < 1)
    seen = []
    total = 0
    for tri in combinations(range(15),3):
        if any(cr(n[tri[k-1]],n[tri[k]])<=0 for k in range(3)):
            continue
        for labels in product(range(4),repeat=3):
            side = cr(en,diff(project(tri,labels),p))
            require(side >= 0)
            if not side:
                seen.append((tri,labels))
            total += 1
    require(total==6144 and set(seen)=={pi,qi} and len(seen)==2)
    if old:
        dp,dq = project(*pi,inputs=dx),project(*qi,inputs=dx)
        de = diff(dq,dp)
        dlog = 2*((cr(dp,q)+cr(p,dq))/cr(p,q)
                  -sum(x0*y0 for x0,y0 in zip(en,de))/norm(en))
        deriv = A*value*dlog
        require(Q(17,10**7) < deriv < Q(18,10**7))
        require(A*value*10**14//1 == 24732437892449)
        print("B old area derivative times 10^10 floored",deriv*10**10//1)
    else:
        lower = Q(24732437929651657568,10**20)
        require(lower < A*value < lower+Q(1,10**20))
        print("B refined squared scale",value)
        print("B refined area times 10^20 floored",A*value*10**20//1)
    print("B compact sides 4, distances 6, supports",total,"contacts",len(seen))
if __name__=='__main__':
    compact(Q(1147832,10**7),Q(-681096,10**6),True)
    compact(Q(114773100689,10**12),Q(-681028609760,10**12),False)
    print("B compact PASS")

# An algebraic extremizer.  Work over Q(sqrt(discriminant)).
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]

def mul(x,y):
    return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]

def conj(x):
    return (x[0],-x[1])

def times(a,z):
    return (a*z[0],a*z[1])

def coeff(indices, labels):
    weights=[cr(n[indices[i-2]],n[indices[i-1]]) for i in range(3)]
    require(min(weights)>0)
    den=sum(c*h[i] for c,i in zip(weights,indices))
    return [tuple(sum(100*Q(c,den)*n[i][k] for c,i,j in zip(weights,indices,labels)
                      if j>t) for k in range(2)) for t in range(3)]

P1,P0,P3=coeff((4,12,14),(3,0,1))
Q1,Q0,Q3=coeff((4,6,14),(3,2,1))
R0,S0=add(P1,P3),add(Q1,Q3)
dP,dR=diff(Q0,P0),diff(S0,R0)
aa=4*norm(dP)-norm(dR)
bb=8*dot(P0,dP)-2*dot(R0,dR)
cc=4*norm(P0)-norm(R0)
disc=bb**2-4*aa*cc
from math import isqrt
require(aa!=0 and cc*(aa+bb+cc)<0 and disc>0)
require(isqrt(disc.numerator*disc.denominator)**2!=disc.numerator*disc.denominator)

class Quad:
    def __init__(self,x,y=0):
        self.x,self.y=(x.x,x.y) if isinstance(x,Quad) else (Q(x),Q(y))
    def __neg__(self):
        return Quad(-self.x,-self.y)
    def __add__(self,h):
        h=Quad(h)
        return Quad(self.x+h.x,self.y+h.y)
    __radd__=__add__
    def __sub__(self,h):
        return self+(-h)
    def __rsub__(self,h):
        return -self+h
    def __mul__(self,h):
        h=Quad(h)
        return Quad(self.x*h.x+disc*self.y*h.y,self.x*h.y+self.y*h.x)
    __rmul__=__mul__
    def __truediv__(self,h):
        h=Quad(h)
        v=h.x*h.x-disc*h.y*h.y
        return self*Quad(h.x/v,-h.y/v)
    def __pow__(self,n):
        require(n==2)
        return self*self
    def __eq__(self,h):
        v=self-h
        return v.x==0 and v.y==0
    def __gt__(self,h):
        v=self-h
        if v.y>0:
            return v.x>=0 or v.y*v.y*disc>v.x*v.x
        return v.x>0 and v.x*v.x>v.y*v.y*disc
    def __lt__(self,h):
        return (-self)>(-h)

def ratio(x,y):
    return times(Quad(1)/norm(y),mul(x,conj(y)))

def peak():
    lam=next(t for t in (Quad(-bb,i)/(2*aa) for i in [-1,1]) if 0<t<1)
    require(aa*lam**2+bb*lam+cc==0)
    U,V=add(P0,times(lam,dP)),add(R0,times(lam,dR))
    value=norm(U)
    require(4*value==norm(V)>0)
    z=ratio(times(2,U),V)
    r,s=dot(U,dP),dot(U,mul(dR,z))
    require(r>0>s and norm(z)==1 and z[0]>0 and z[1]>0)
    a=r/(2*r-s)
    b=1-2*a
    require(0<a<Q(1,2))
    k=ratio(times(2,add(times(1-lam,diff(P1,P3)),times(lam,diff(Q1,Q3)))),V)
    require(norm(k)<Q(2,5) and k[0]**2>Q(42,100)**2)
    def eval3(row):
        first,middle,last=row
        return add(times(b,middle),times(a,mul(add(first,last),z)))
    p,q=eval3((P1,P0,P3)),eval3((Q1,Q0,Q3))
    third=eval3(coeff((4,6,14),(1,2,0)))
    require(add(p,times(lam,diff(q,p)))==U and dot(U,diff(q,p))==0)
    six=[p,q,third]+[times(-1,t) for t in (p,q,third)]
    for i,x in enumerate(six):
        y=six[(i+1)%6]
        gap=cr(x,y)**2-value*norm(diff(x,y))
        require(cr(x,y)>0 and (gap==0 if i%3==0 else gap>0))
    # Explicit translation at rotation U/|U| after clearing |U|.
    t=times(a,conj(z))
    vertices=[(0,0),t,add(t,(b,0)),add(times(2,t),(b,0))]
    def rhs(i,j):
        return value*h[i]/100-dot(n[i],mul(U,vertices[j]))
    f,g=rhs(4,3),rhs(14,1)
    den=cr(n[4],n[14])
    shift=((f*n[14][1]-g*n[4][1])/den,(n[4][0]*g-n[14][0]*f)/den)
    contacts={(4,3),(6,2),(12,0),(14,1)}
    for i,j in product(range(15),range(4)):
        slack=rhs(i,j)-dot(n[i],shift)
        require(slack==0 if (i,j) in contacts else slack>0)
    lo=24732437929651657568806404126003278258
    require(lo<10**38*A*value<lo+1)
    require(Q(55784733682225708,10**17)<lam<Q(55784733682225709,10**17))
    require(Q(1147731006889,10**13)<a<Q(114773100689,10**12))
    print("B algebraic peak x10^38 floor",lo,"translation tests",60,"contacts",4)
    print("B strict asymmetric branch bounds PASS")

if __name__=='__main__':
    peak()
