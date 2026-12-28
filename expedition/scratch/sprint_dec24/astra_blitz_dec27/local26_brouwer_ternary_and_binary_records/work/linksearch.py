from scan import *
from math import gcd,lcm
def links(n,w,k,m):
 p=n-k;y=w-k
 avg=m*P(w,k)//P(n,k)
 if avg>350 or avg<1:return
 def U(x):
  t=x*y//p
  return (2*t+1)*y*x-p*t*(t+1)
 # The min load is linear between consecutive breakpoints.
 a=sorted({x for b in range(max(0,avg*y//p-2*y-1),avg*y//p+2*y+4) for x in (b*p//y, (b*p+y-1)//y)})
 i=max(x for x in a if x<=avg)
 j=min(x for x in a if x>avg)
 while True:
  slopes=[(F((U(x)-U(i))*(j-i)-(U(j)-U(i))*(x-i),(j-i)*(x-i)*(x-j)),x) for x in a if x<i or x>j]
  if not slopes:break
  h=min(slopes)[0]
  if h>=F(y*y,p):break
  slope=F(U(j)-U(i),j-i)-h*(i+j)
  intercept=U(i)-h*i*i-slope*i
  A=lcm(h.denominator,slope.denominator,intercept.denominator)
  B,u,v=[int(A*z) for z in (h,slope,intercept)]
  # For x >= z the extension by a whole period preserves the inequality.
  z=max(0,(p*u//(A*y*y-B*p)-p)//2+1)
  if B and z<=1500 and all(A*U(x)>=B*x*x+u*x+v for x in range(z+p)):
   yield A,B,u,v,z
  i=min([i]+[x for r,x in slopes if r==h])
  j=max([j]+[x for r,x in slopes if r==h])
def test(n,d,w,m,krange):
 R=cwlp(n,d,w);X=[w,*range(w-d//2+1)]
 for k in krange:
  for A,B,u,v,z in links(n,w,k,m):
   rhs=m*u*P(w,k)+v*P(n,k)
   V=[m*m*(A*P(x,k+1)-B*P(x,k))-rhs for x in X]
   if V[0]<0:continue
   optimum,terms=solve(R+[V])
   if optimum>=m: continue
   weights={i:(x*m*m if i>w else x) for i,x in terms}
   if w+1 not in weights: continue
   den=lcm(*(v.denominator for v in weights.values()))
   nums={k:int(y*den) for k,y in weights.items()}
   div=gcd(*nums.values())
   nums={k:y//div for k,y in nums.items()}
   coeff=nums.pop(w+1)
   def score(x):
    return coeff*(A*P(x,k+1)-B*P(x,k))+sum(y*J(n,w,r,x) for r,y in nums.items())
   lim=max(map(score,X[1:]))
   if m*(score(w)+(m-1)*lim)>=coeff*rhs:raise ArithmeticError
   return [k,A,B,u,v,z,coeff,lim,*[z for t in nums.items() for z in t]]
def best(n,d,w,b,a):
 kr=range(1,min(w,w-d//2+2))
 if int(solve(cwlp(n,d,w))[0])>b+max(80,b//24):return None
 t=test(n,d,w,b,kr)
 if not t:return None
 lo=a or 1;hi=b-1
 while hi>lo:
  m=(hi+lo+1)//2
  cand=test(n,d,w,m,[t[0]])
  if cand:t=cand;hi=m-1
  else:lo=m
 return [hi,'N',*t]
if __name__=='__main__':
 known={tuple(map(int,row.split()[1:4])):int(row.split()[5]) for row in open('deliverable/certificates.txt') if int(row.split()[3])}
 for z in sorted(json.load(open('deliverable/evidence/baselines.json')),key=lambda z:(-int((z['n'],z['d'],z['w']) in known),z['n'])):
  n,d,w,old,a=z['n'],z['d'],z['w'],z['upper'],z['lower']
  if not w:continue
  b=known.get((n,d,w),old)
  o=best(n,d,w,b,a)
  if o:print(2,n,d,w,old,*o,flush=True)
