from dist2 import *
import sys
from functools import cache
@cache
def coeff(q,t):
 s=100-t
 if q>150:return (F(10000,4*(t-100//q-1)*s),)*2
 A=max(F(q*(100*i-t*q),s*i*(i-1)) for i in range(2,q+1))
 B=max([F(q,q+1)]+[F(100*(q*i-i+1)-t*q*q,s*i*(i-1)) for i in range(2,q+1)])
 return A,B
def compute(data):
 G=defaultdict(list)
 for d,p in data:
  factors=fac(d);q=max(factors)
  k=d if q<=3 else d//(q**factors[q])
  h=d if q<=150 else k
  a,b=coefficients2(h,d,p)
  G[q].append((k,a,b,d,sum(1<<s for s in fac(k) if s>3)))
 H=0
 S=sorted(G[2]+G[3])
 for i,(d,a,b,*_) in enumerate(S):
  H+=F(1,d)-max([F(1,d*e) for e,x,y,*_ in S[:i] if gcd(d,e,a*y-b*x)==1]+[0])
 print('base',len(data),len(S),repr_f(H),flush=True)
 X=Y=Z=0;L=10**16;count=0; moments=Counter()
 for q,T in sorted(G.items()):
  if q<5 or len(T)<2:continue
  for i,(k,a,b,d,h) in enumerate(T):
   for n,c,f,e,t in T[i+1:]:
    count+=1
    r=(h|t).bit_count()
    g=a*f-b*c
    z=gcd(k,n,g)
    u=2*z*L
    v=d*e
    x=(u+v-1)//v
    moments[q,r,int(q<=150 and d==k*q and e==n*q and g%q!=0)]+=x
 for t in [25,30,33,35,37,40,42,45]:
  C=H+sum(F(v,L)*F(100,100-t)**r*coeff(q,t)[u] for (q,r,u),v in moments.items())
  print(t,repr_f(C),int((1-C)*10000))
if __name__=='__main__':
 data=json.load(open('data.json'))
 for N in [20000,30000,40000]:
  a=[(d,p) for d,p in data if d<=N]
  compute(a)
