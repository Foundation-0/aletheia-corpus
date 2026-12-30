from math import factorial,prod,gcd
from collections import Counter
from ast import literal_eval
def ch(A):
 layers=[A]
 for k in range(1,43):
  u=Counter()
  for t,v in layers[-1].items():
   for i,x in enumerate(t):
    if x and (not i or x>t[i-1]+1):
     u[t[:i]+(x-1,)+t[i+1:]]+=x*v
  layers.append({t:c//k for t,c in u.items() if c})
 cur=layers.pop()
 while layers:
  u=Counter({t:v*5**(42-len(layers)) for t,v in layers.pop().items()})
  for t,v in cur.items():
   for i,x in enumerate(t):
    if i==6 or x+1<t[i+1]:u[t[:i]+(x+1,)+t[i+1:]]-=v
  cur=u
 if any(v%5**42 for v in cur.values()):raise ValueError
 return {t:v//5**42 for t,v in cur.items() if v}
def val(x,p):
 if not x:return 9999
 a=0
 while x%p==0:a+=1;x//=p
 return a
def target(A,t,d):
 t=tuple(sorted(t[:d],key=lambda x:t[:d].count(x)))+t[d:]
 last=t.index(t[d-1])
 def rec(i,uu,bb,sign):
  if i==last:
   if uu[-1]>t[i]:return 0
   b=bb+[t[i]-x for x in uu]
   v=A.get(tuple(sorted(b))+ex,0)
   if v:return sign*v*(-1)**sum(x>y for i,y in enumerate(b) for x in b[:i])
   return 0
  s=0
  for k,x in enumerate(uu):
   if x>t[i]:continue
   if i and t[i]==t[i-1] and x<t[i]-bb[-1]:continue
   if t[i]-x in bb:continue
   s+=rec(i+1,uu[:k]+uu[k+1:],bb+[t[i]-x],sign*(-1)**k)
  return s
 tot=0
 for a,v in A.items():
  ex=tuple(x-y for x,y in zip(t[d:],a[d:]))
  if any(x<0 for x in ex) or any(x>y for x,y in zip(a[:d],sorted(t[:d]))):continue
  tot+=v*rec(0,a[:d],[],1)
 return tot*prod(map(factorial,t))*prod(map(factorial,Counter(t[:d]).values()))
def trial(n,A):
 d=5 if n==6 else n
 U=gcd(*(x*prod(map(factorial,t)) for t,x in A.items()))
 ps=[2,3,5,7,11,13,17,19,23,29,31,37,41]
 print('u',n,[val(U,p) for p in ps],flush=True)
 R=0
 N=72 if n==6 else 126
 for k in range(d//2+1):
  for w in range(0,41,2 if n==6 else 41):
   for u in range(0,40 if k else 1):
    v,r=divmod(N-w-k*u,d-k)
    if r or v<0:continue
    t=(u,)*k+(v,)*(d-k)+((w,) if n==6 else ())
    x=target(A,t,d)
    if x and gcd(R,x)!=R:
     R=gcd(R,x)
     print(t,[val(x,p) for p in ps],'min',[val(R,p) for p in ps],flush=True)
if __name__=='__main__':
 from sys import argv
 for z in argv[1:]:
  n=int(z[0])
  A=literal_eval(open('q'+str(n)).read())
  if z.endswith('x'):
   A=ch(A)
   with open('q7x','w') as f:f.write(repr(A))
  trial(n,A)
