from scan import *
from math import gcd
def U(r,v,z):t=v*z//r;return (2*t+1)*z*v-r*t*(t+1)
def fun(n,d,w,m):
 R=cwlp(n,d,w);X=[w,*range(w-d//2+1)]
 if int(solve(R)[0])>m+50:return
 for k in range(1,w):
  p=n-k; y=w-k
  avg=m*C(w,k)//C(n,k)
  if avg*y<p//2:break
  for h in range(1,min(y*y//p+1,8)+1):
   if h*p>y*y:continue
   def f(x):return U(p,y,x)-h*x*x
   s=max(0,avg-2*p//y-3); z=avg+2*p//y+4
   a=list(range(s,z))
   lo=max((i for i in a if i<=avg),default=0)
   slope=min((F(f(j)-f(i),j-i),j) for i in [lo] for j in a if j>avg)
   while lo>s and f(lo-1)<f(lo)-slope[0]:
    lo-=1
    slope=min((F(f(j)-f(lo),j-lo),j) for j in a if j>avg)
   l=min((F(f(j)-f(i),j-i)*(m*P(w,k)-i*P(n,k))+P(n,k)*f(i),i,j) for i in a if i<=avg for j in a if j>avg)
   rhs,i,j=l
   V=[m*m*(P(x,k+1)-h*P(x,k))-rhs for x in X]
   if V[0]<0:continue
   v,u=solve(R+[V])
   if v<m:
    slope=F(f(j)-f(i),j-i)
    if any(f(x)<slope*(x-i)+f(i) for x in range(m+1)):continue
    return k,h,slope,f(i)-i*slope,v
for line in open('deliverable/certificates.txt'):
 q,n,d,w,b,m=map(int,line.split()[:6])
 if w:
  v=fun(n,d,w,m)
  if v:print(n,d,w,m,v,flush=True)
