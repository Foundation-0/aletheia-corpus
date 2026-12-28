import json
from math import comb
data=json.load(open('deliverable/evidence/table.json'))['rows']
T={(n,d,w):hi for n,d,w,lo,hi in data if hi}
print(len(data),len(T))
for raw in (True,False):
 V={}
 for n in range(1,81):
  for d in (6,8,10,12):
   h=d//2
   for w in range(0,min(12,n//2)+1):
    def get(n,w):
        w=min(w,n-w)
        return V.get((n,d,w),1)
    if w<h:V[n,d,w]=1;continue
    a,b,c=get(n-1,w-1),get(n-2,w-2),get(n-1,w)
    j=n*a//w; k=n*c//(n-w)
    m=min(j,k)
    S=n*a-m*w
    if a*(w-1)==(n-1)*b and S and (S-1)*b<w-1:m-=1
    r=m
    if w*w>=n*(w-h):
     while m>=2:
        q,s=divmod(m*w,n)
        if q*(n*(q-1)+2*s)<=(w-h)*m*(m-1):break
        m-=1
    if (n,d,w) in T and m<T[n,d,w]: print(raw,n,d,w,T[n,d,w],m,'1',a,j,'2',b,'0',c,k,'S',S,'r',r)
    V[n,d,w]=m if raw else min(m,T.get((n,d,w),m))
