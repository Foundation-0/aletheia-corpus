from itertools import combinations,product
from math import isqrt
from collections import Counter,defaultdict
from fractions import Fraction as F
S=[(0,0), (-2,1), (-1,-1), (0,2), (2,0), (-2,-1), (1,-3), (3,-2)]
def norm(p):
 a,b=p
 return a*a+a*b+b*b
def dist(p,q):
 return norm((p[0]-q[0],p[1]-q[1]))
def census(S):
 old={dist(p,q) for p,q in combinations(S,2)}
 bis=set()
 for p,q in combinations(S,2):
  a,b=p[0]-q[0],p[1]-q[1]
  bis.add((2*a+b,2*b+a,norm(p)-norm(q)))
 rational=set()
 irrational={}
 for (a,b,c),(d,e,f) in combinations(bis,2):
  k=a*e-b*d
  if k:rational.add((F(c*e-b*f,k),F(a*f-c*d,k)))
 def cut(p,d,line):
  x,y=p
  a,b,c=line
  L=4*(a*a-a*b+b*b)
  l=c-a*x-b*y
  D=d*L-3*l*l
  if D<0:return
  for g in (1,-1):
   X=x*L+2*l*(2*a-b)
   Y=y*L+2*l*(2*b-a)
   u=2*g*b
   v=-2*g*a
   s=isqrt(D)
   if s*s==D:
    rational.add((F(X+s*u,L),F(Y+s*v,L)))
    continue
   def tag(X,Y,u,v):
    r=F(X*X+X*Y+Y*Y+D*(u*u+u*v+v*v),L*L)
    m=(2*X+Y)*u+(X+2*Y)*v
    return (r,F(m*abs(m)*D,L**4))
   T=set()
   for i,j in S:
    z=tag(X-i*L,Y-j*L,u,v)
    if z[1] or z[0] not in old:T.add(z)
   irrational[(F(X,L),F(Y,L),F(u*abs(u)*D,L*L),F(v*abs(v)*D,L*L))]=frozenset(T)
 for p,d in product(S,old):
  for line in bis:cut(p,d,line)
 for p,q in combinations(S,2):
  a,b=p[0]-q[0],p[1]-q[1]
  for d,e in product(old,repeat=2):
   cut(p,d,(2*a+b,2*b+a,norm(p)-norm(q)-d+e))
 print(Counter(map(len,irrational.values())),len(rational))
 return rational-set(S),Counter(irrational.values())
exec(open('test.py').read().split('def search(')[0])
exec('def go(S,bound):\n old={dist(p,q) for p,q in combinations(S,2)}\n out={p:{dist(p,q) for q in S}-old for p in census(S)[0] if stats(S+[p])==(0,0)}\n print(Counter(map(len,out.values())))\n'+open('ext.py').read().split(' old,out=extend(S,bound)\n')[1].split("if __name__")[0])
go(S,6)
