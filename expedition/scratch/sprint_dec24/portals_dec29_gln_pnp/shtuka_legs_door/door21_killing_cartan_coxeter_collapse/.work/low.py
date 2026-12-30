from math import factorial,prod,comb
from itertools import combinations
from collections import Counter
from ast import literal_eval
def val(x,p):
 if not x:return 9999
 a=0
 while x%p==0:a+=1;x//=p
 return a
def lead(A,p):
 U={t:c*prod(map(factorial,t)) for t,c in A.items()}
 lo=min(val(x,p) for x in U.values())
 B={t:(x//p**lo)%p for t,x in U.items() if x//p**lo%p}
 m=len(next(iter(B)))
 r=range(m)
 print('min',p,lo,len(B),flush=True)
 def sh(t):
  return tuple(sum(x//(p**i)%p for x in t) for i in range(5))
 groups={}
 for t in B:groups.setdefault(sh(t),[]).append(t)
 seen=set()
 for h,g in sorted(groups.items(),key=lambda z:len(z[1])):
  for j,f in sorted(groups.items(),key=lambda z:len(z[1])):
   if (j,h) in seen or any(x+y>(p-1)*m for x,y in zip(h,j)):continue
   seen.add((h,j))
   print(h,j,len(g),len(f),flush=True)
   total=Counter()
   table={(a,b):comb(a+b,b)%p for a in range(79) for b in range(79)}
   for a in g:
    for b in f:
     if a>=b and j==h and a!=b:continue
     choices=[[(i,table[x,y]) for i,y in enumerate(b) if table[x,y]] for x in a]
     order=sorted(r,key=lambda k:len(choices[k]))
     def go(i,mask,ts,v):
      if i==m:
       total[tuple(sorted(ts))]+=v
       return
      l=order[i]
      for k,u in choices[l]:
       if mask>>k&1:continue
       s=a[l]+b[k]
       if ts.count(s)>=p-1:continue
       go(i+1,mask|1<<k,ts+[s],v*u*(-1)**((mask>>k).bit_count()))
     go(0,0,[],B[a]*B[b]*(1+(a!=b))*(-1)**sum(x>y for i,y in enumerate(order) for x in order[:i]))
   print(len(total),[(x,y%p) for x,y in total.items() if y%p][:2],flush=True)
   if any(y%p for y in total.values()):return
A=literal_eval(open('a.txt').read())
for p in (3,5):lead(A,p)
