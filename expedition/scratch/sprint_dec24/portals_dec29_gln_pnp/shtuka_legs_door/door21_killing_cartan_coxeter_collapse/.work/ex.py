from itertools import combinations,product
from math import factorial,prod
from collections import Counter
def parts(s,k,lo=0,hi=120,step=1):
 if k==1:
  if lo<=s<=hi and (s-lo)%step==0:yield (s,)
  return
 for i in range(lo,min(hi,(s-step*k*(k-1)//2)//k)+1,step):
  for p in parts(s-i,k-1,i+step,hi,step):yield (i,)+p
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def axes(n):
 return ([tuple(2*int(i==j)-2*int(j==5) for j in range(8)) for i in range(5)]+[(1,1,1,1,1,-5,1,-1)] if n==6 else
 [tuple(2*int(i==j)-1 for j in range(7))+(5,) for i in range(7)] if n==7 else
 [tuple(4*int(i==j) for j in range(8)) for i in range(8)])
def roots(n):
 R=[]
 for i,j in combinations(range(8),2):
  for b in ((-2,2) if n==8 else (-2,)):
   if n!=6 or (i<6)==(j<6):
    R.append(tuple(2*int(l==i)+b*int(l==j) for l in range(8)))
 for v in product((1,-1),repeat=8):
  if v[0]>0 and (n==8 and prod(v)==-1 or n<8 and sum(v)==0 and (n==7 or sum(v[:6])==0)):R.append(v)
 return R
def orbit(n):
 R=roots(n)
 axis=axes(n)
 d=5 if n==6 else n
 rho=tuple(map(sum,zip(*R)))
 print('root',n,len(R),rho,flush=True)
 def canon(w):
  a=tuple(map(abs,w)) if n==8 else w[:d]
  sign=(-1)**sum(x>y for i,y in enumerate(a) for x in a[:i])
  b=sorted(a)
  if n==8 and prod(w)<0:b[0]=-b[0]
  return tuple(b)+w[d:],sign
 root,sg=canon(rho)
 seen={root:sg}
 stack=[root]
 while stack:
  v=stack.pop()
  for s in R:
   j=dot(v,s)
   if j%4:raise ArithmeticError
   b,sg=canon(tuple(x-y*(j//4) for x,y in zip(v,s)))
   c=-seen[v]*sg
   if b in seen:
    if seen[b]!=c: raise ValueError(b,v,s)
   else:
    stack.append(b)
    seen[b]=c
 print(len(seen),flush=True)
 cs=Counter()
 for w,c in seen.items():
  v=tuple(dot(e,w)//8 for e in axis)
  if any(dot(e,w)%8 for e in axis):raise ArithmeticError
  if n==7 and v[0]+v[-1]>0:
   v=tuple(-x for x in reversed(v))
  cs[v]+=c
 return cs
def calc(n):
 cs=orbit(n)
 print('cosets',len(cs),flush=True)
 d=5 if n==6 else n
 rr=range(d)
 A={}
 tables=[]
 for k in range(1,d+1):
  old=list(combinations(rr,k-1))
  tables.append([[(old.index(cols[:i]+cols[i+1:]),j,(-1)**(k-1-i)) for i,j in enumerate(cols)] for cols in combinations(rr,k)])
 for p in range(2 if n==8 else 1):
  N=len(roots(n))
  tt=[t+((N-j,) if n==6 else ()) for j in (range(N+1) if n==6 else (N,)) for t in parts(j,d,p,78,2 if n==8 else 1)]
  dd=dict.fromkeys(tt,0)
  print(len(tt),flush=True)
  for v,c in cs.items():
   if p and not v[0]:continue
   powers=[[x**a for x in v] for a in range(79)]
   cache={():[1]}
   def wedge(t):
    if t in cache:return cache[t]
    w=wedge(t[:-1])
    h=powers[t[-1]]
    a=[sum(w[i]*h[j]*z for i,j,z in l) for l in tables[len(t)-1]]
    cache[t]=a
    return a
   for t in tt: dd[t]+=c*wedge(t[:d])[0]*(powers[t[-1]][-1] if n==6 else 1)
  for t,v in dd.items():
   if v:
    b=prod(factorial(x) for x in t)
    v*=128 if n==8 else 1
    if v%b:raise ValueError(t,v)
    A[t]=v//b
  print('count',len(A),flush=True)
 return A
if __name__=='__main__':
 for n in (6,7,8):
  A=calc(n)
  with open('q'+str(n),'w') as f:f.write(repr(A))
