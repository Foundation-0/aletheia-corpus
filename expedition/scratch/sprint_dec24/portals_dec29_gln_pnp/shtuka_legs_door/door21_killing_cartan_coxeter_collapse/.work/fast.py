from collections import Counter
from itertools import combinations
from math import prod, factorial
from sys import argv
R={}
def init():
 for line in open('t.txt'):
  v,*a,c=map(int,line.split())
  if v<108:R[tuple(a)]=(v,c,tuple(sum(x>>i&1 for x in a) for i in range(6)))
def ck(t,cap):
 t=tuple(sorted(t))
 mult=sum(j-j.bit_count() for j in Counter(t).values())
 cost=240-sum(j.bit_count() for j in t)+mult
 lim=cap-cost
 sym=any(y%2 and c%2 for y,c in Counter(t).items())
 T=tuple(sum(x>>i&1 for x in t) for i in range(7))
 print(t,cost,lim,sym,flush=True)
 def can(v,h):
  rem=cap-mult-v-103-int(sym)
  # digit column lower bound
  carry=0
  for x,y in zip(h,T):
   carry=max(0,(x-y+carry+1)//2)
   rem-=carry
  return rem>=0
 D={}
 for a,(v,c,h) in R.items():
  if v>cap-103-mult-int(sym) or (c&-c)>2**(lim-int(sym)) or any(y>x for y,x in zip(a,t)) or not can(v,h):continue
  D[a]=c
 print('d',len(D),flush=True)
 tot=0
 num=0
 # put most frequent last
 n=Counter(t).most_common()[0][0]
 t=tuple(x for x in t if x!=n)+(n,)*t.count(n)
 last=t.index(n)
 for a,d in D.items():
  def rec(i,uu,bb,sgn,slack):
   nonlocal tot,num
   if i==last:
    if uu[-1]>n:return
    ll=bb+[n-x for x in uu]
    b=tuple(sorted(ll))
    z=D.get(b)
    if z and b>=a:
     num+=1
     tot+=sgn*d*z*(1+int(a!=b))*(-1)**sum(x>y for i,y in enumerate(ll) for x in ll[:i])
    return
   for k,x in enumerate(uu):
    if x>t[i]:break
    if i and t[i]==t[i-1] and x<t[i]-bb[-1]:continue
    y=t[i]-x
    if y in bb:continue
    rem=slack-x.bit_count()-y.bit_count()+t[i].bit_count()
    if rem>=0:rec(i+1,uu[:k]+uu[k+1:],bb+[y],sgn*(-1)**k,rem)
  rec(0,a,[],1,cap-mult-int(sym)-R[a][0]-103)
 print('ans',num,cost+(tot&-tot).bit_length()-1 if tot else 'inf',tot%1024,flush=True)
if __name__=='__main__':
 init()
 for t in [(7,22,27,29,31,31,31,62),(13,14,29,29,31,31,31,62),(15,15,29,29,29,30,31,62),(11,14,30,30,31,31,31,62),(15,15,27,30,30,30,31,62),(15,15,27,29,31,31,31,61),(15,15,15,27,31,31,47,59)]:ck(t,210)
