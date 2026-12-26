import json
from indices import *
from collections import defaultdict
from math import prod
F=Fraction
def repr_f(f):
 return str(1000000*f//1)
def logs(d,p):
 Q=fac(d)
 for r in range(1,p):
  h=pow(r,(p-1)//d,p)
  if all(pow(h,d//q,p)!=1 for q in Q):break
 t=h;a=b=None
 for i in range(1,d):
  if t==2:a=i
  if t==3:b=i
  if a and b:return a,b
  t=t*h%p
 raise ValueError
def groups(data):
 out=defaultdict(list)
 for d,p in data:
  Q=fac(d)
  q=max(Q)
  a,b=logs(d,p)
  k=d//q**Q[q]
  out[q].append((d,k,a,b,set(fac(k))))
 return out
def dist(A,q,M):
 first=second=F()
 for d,k,a,b,Q in A:
  first+=F(1,d)*prod(M[s] for s in Q)
  for e,m,c,f,T in A:
   second+=F(gcd(a*f-b*c,k,m),d*e)*prod(M[s] for s in Q|T)
 return first,second
def run(G,D={}):
 M={};U=F()
 for q in sorted(G):
  first,second=dist(G[q],q,M)
  delta=D.get(q,F(1,2))
  Y=second/(4*delta*(1-delta)) if delta else first
  M[q]=1/(1-delta)
  U+=Y
  if q<53:print(q,len(G[q]),*map(repr_f,[delta,first,second,Y,U]))
 print('total',repr_f(U))
if __name__=='__main__':
 G=groups(json.load(open('data.json')))
 run(G,{q:F() for q in [2,3,5]})
