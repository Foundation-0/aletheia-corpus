from ast import literal_eval
from math import comb,prod,factorial
from itertools import combinations
A=literal_eval(open('a.txt').read())
def val(x,p):
 if not x:return 9999
 a=0
 while x%p==0:a+=1;x//=p
 return a
def coeff(u,v,k):
 total=0
 for a,c in A.items():
  if a[k-1]>u or a[-1]>v:continue
  for left in combinations(range(8),k):
   if a[left[-1]]>u:continue
   s=[u-a[i] if i in left else v-a[i] for i in range(8)]
   b=tuple(sorted(s))
   d=A.get(b)
   if d:
    n=sum(y>x for i,x in enumerate(s) for y in s[:i])
    total+=(-1)**n*c*d
 return total*factorial(k)*factorial(8-k)*factorial(u)**k*factorial(v)**(8-k)
ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
d=[999]*len(ps)
for k in range(1,8):
 for u in reversed(range(31)):
  if u==30 and k!=1:continue
  v,r=divmod(240-u*k,8-k)
  if r or (v-u)%2 or v>114:continue
  if all(factorial(u)**k*factorial(v)**(8-k)%(p**x)==0 for p,x in zip(ps,d)):continue
  x=coeff(u,v,k)
  tab=[val(x,p) for p in ps]
  if any(i<j for i,j in zip(tab,d)):
   d=list(map(min,tab,d))
   print(k,u,v,tab,'min',d,flush=True)
