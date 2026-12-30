from collections import Counter
from itertools import combinations
from math import prod, factorial
from sys import argv
def ck(t,cap):
 t=tuple(sorted(t))
 mult=sum(j-j.bit_count() for j in Counter(t).values())
 cost=240-sum(j.bit_count() for j in t)+mult
 lim=cap-cost
 sym=any(y%2 and c%2 for y,c in Counter(t).items())
 print(t,cost,lim,sym,flush=True)
 D={}
 for line in open('t.txt'):
  v,*a,c=map(int,line.split())
  if v>cap-103-mult-int(sym) or (c&-c)>2**(lim-int(sym)) or any(y>x for y,x in zip(a,t)):continue
  D[tuple(a)]=c
 print('d',len(D),flush=True)
 tot=0
 num=0
 for a,d in D.items():
  def rec(i,uu,bb,sgn):
   nonlocal tot,num
   if i==8:
    b=tuple(sorted(bb))
    z=D.get(b)
    if z and b>=a:
     num+=1
     tot+=sgn*d*z*(1+int(a!=b))*(-1)**sum(x>y for i,y in enumerate(bb) for x in bb[:i])
    return
   for k,x in enumerate(uu):
    if x>t[i]:break
    if i and t[i]==t[i-1] and x<t[i]-bb[-1]:continue
    y=t[i]-x
    if y in bb:continue
    if cost-int(mult)+0==206+0 and y&x:continue
    rec(i+1,uu[:k]+uu[k+1:],bb+[y],sgn*(-1)**k)
  rec(0,a,[],1)
 print('ans',num,cost+(tot&-tot).bit_length()-1,tot%1024,flush=True)
if __name__=='__main__':ck(list(map(int,argv[1:])),210)
