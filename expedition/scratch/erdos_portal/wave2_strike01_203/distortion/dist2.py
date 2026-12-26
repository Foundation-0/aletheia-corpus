from dist import *
from math import lcm
from itertools import combinations,combinations_with_replacement
from functools import lru_cache
from collections import Counter
def order(d,p):
 a=d
 for q,e in fac(d).items():
  for _ in range(e):
   if pow(2,a//q,p)==1:a//=q
   else:break
 return a
def coefficients(d,p):
 # for q|d choose 2 if primitive, else 3
 a=b=0
 for q,e in fac(d).items():
  s=q**e
  m=d//s
  x,y=pow(2,m,p),pow(3,m,p)
  if pow(x,s//q,p)==1:x,y=y,x;flip=True
  else:flip=False
  t=1
  for j in range(s):
   if t==y:break
   t=t*x%p
  else:raise ValueError
  if flip:a+=j*m;b+=m
  else:a+=m;b+=j*m
 return a%d,b%d
def groups2(data):
 out=defaultdict(list)
 for d,p in data:
  Q=fac(d)
  q=max(Q)
  k=d//q**Q[q] if q>3 else d
  a,b=coefficients(k,p) if k==d else coefficients2(k,d,p)
  out[q].append((k,a,b,d))
 return out
def coefficients2(k,d,p):
 a=b=0
 for q,e in fac(k).items():
  s=q**e
  m=d//s
  x,y=pow(2,m,p),pow(3,m,p)
  if pow(x,s//q,p)==1:x,y=y,x;flip=True
  else:flip=False
  t=1
  for j in range(s):
   if t==y:break
   t=t*x%p
  else:raise ValueError
  if flip:a+=j*m;b+=m
  else:a+=m;b+=j*m
 return a%k,b%k
@lru_cache(None)
def pair(x,y):
 d,a,b,_=x;e,c,f,_=y
 return d*e//gcd(d,e,a*f-b*c)
def ordlist(I):
 return lcm(*(x[0] for x in I),*(pair(x,y) for x,y in combinations(I,2)))
def restrict(I,S):
 # return upper on conditional fraction I remaining after removing S
 n=ordlist(I)
 T=[];f=F(1)
 for s in S:
  if all(n*s[0]%pair(x,s)==0 for x in I) and lcm(n,*(pair(x,s) for x in I))==n*s[0]:
   v=sum((F(1,pair(t,s)) for t in T),F())
   # given both individually independent of I, pair overlap may be greater if I incl joint relationship
   v=sum((F(1,lcm(pair(t,s),s[0]*n,t[0]*n)//n) for t in T),F())
   if v<F(1,s[0]):f-=F(1,s[0])-v;T.append(s)
 return f
def bound(G,D={},power=2,n=5,verbose=False):
 B=sorted(G[2]+G[3])
 U=sum(F(1,x[0])*restrict([x],B[:i]) for i,x in enumerate(B))
 if verbose:print('base',repr_f(U))
 M={2:F(1),3:F(1)};r=F()
 for q in sorted(G):
  if q<5:continue
  delta=D.get(q,F(2,5))
  m=power.get(q,2) if isinstance(power,dict) else power
  c=F((m-1)**(m-1),m**m)/(delta**(m-1)*(1-delta))
  A=G[q]
  Y=F()
  from math import factorial
  T=Counter((k,a,b,d//k) for k,a,b,d in A)
  for R in combinations_with_replacement(T,m):
   I=tuple(dict.fromkeys(R))
   N=ordlist(I)
   u=F(prod(T[x] for x in R)*factorial(m), prod(factorial(v) for v in Counter(R).values())*N*prod(x[-1] for x in R))
   u*=prod(M[s] for s in fac(N))
   if n:u*=restrict(I,B[:n])
   Y+=u
  M[q]=1/(1-delta)
  Y*=c;U+=Y
  if verbose and q<=53:print(q,len(A),*map(repr_f,[delta,Y,U]))
 print('total',repr_f(U))
 return U
if __name__=='__main__':
 import sys
 E=int(sys.argv[1])
 G=groups2([x for x in json.load(open('data20000.json')) if x[0]<=E])
 bound(G,n=int(sys.argv[2]),verbose=True)
