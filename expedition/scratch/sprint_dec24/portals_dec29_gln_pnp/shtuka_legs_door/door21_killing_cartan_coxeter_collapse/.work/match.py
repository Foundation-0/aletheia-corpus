from math import factorial,comb,prod
from collections import Counter
from ast import literal_eval
def val(x,p):
 if not x:return 9999
 a=0
 while x%p==0:a+=1;x//=p
 return a
def match(A,p,target,record=True):
 U={t:c*prod(map(factorial,t)) for t,c in A.items()}
 lo=min(val(x,p) for x in U.values())
 B={t:x//p**lo for t,x in U.items() if val(x,p)<=target-lo}
 m=len(next(iter(B)))
 r=range(m)
 print('min',p,lo,len(B),flush=True)
 def sh(t):
  return tuple(sum(x//(p**i)%p for x in t) for i in range(8))
 groups={}
 for t in B:groups.setdefault((val(B[t],p),sh(t)),[]).append(t)
 seen=set()
 total=Counter()
 mm=max(map(max,A))+1
 fac=[val(factorial(i),p) for i in range(2*mm)]
 table=[[fac[a+b]-fac[a]-fac[b] for b in range(mm)] for a in range(mm)]
 pairs=0
 for (v,h),g in sorted(groups.items(),key=lambda z:len(z[1])):
  for (w,j),f in sorted(groups.items(),key=lambda z:len(z[1])):
   if (w,j,v,h) in seen:continue
   seen.add((v,h,w,j))
   cap=target-2*lo-v-w
   if cap<0:continue
   c=0
   for x,y in zip(h,j):
    c=max(0,(x+y+c-m*(p-1)+p-1)//p)
    cap-=c
   if cap<0:continue
   lim=target-2*lo-v-w
   pairs+=len(g)*len(f)
   if len(g)*len(f)>30000:print(v,h,w,j,len(g),len(f),flush=True)
   for a in g:
    for b in f:
     if a>b and j==h and w==v:continue
     choices=[[(i,table[x][y]) for i,y in enumerate(b) if table[x][y]<=lim] for x in a]
     order=sorted(r,key=lambda k:len(choices[k]))
     if not choices[order[0]]:continue
     def go(i,mask,ts,cap,sign):
      if i==m:
       t=tuple(sorted(ts))
       total[t]+=sign*B[a]*B[b]*(1+(a!=b))*prod(comb(z,a[l]) for z,l in zip(ts,order))
       return
      l=order[i]
      for k,u in choices[l]:
       if u>cap or mask>>k&1:continue
       s=a[l]+b[k]
       cost=u+fac[ts.count(s)+1]-fac[ts.count(s)]
       if cost<=cap:go(i+1,mask|1<<k,ts+[s],cap-cost,sign*(-1)**((mask>>k).bit_count()))
     go(0,0,[],lim,(-1)**sum(x>y for i,y in enumerate(order) for x in order[:i]))
   if record and total: print('hit',len(total),list(total)[:2],flush=True);return
 print('done',pairs,len(total),Counter(val(y,p)+sum(fac[k] for k in Counter(x).values()) for x,y in total.items()),flush=True)
 print([(x,y%p**(target-2*lo+1)) for x,y in total.items() if val(y,p)+sum(fac[k] for k in Counter(x).values())<=target-2*lo][:5])
if __name__=='__main__':
 A=literal_eval(open('a.txt').read())
 match(A,3,99,False)
