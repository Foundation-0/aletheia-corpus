from dist2 import *
def coeff(q):
 if q>100:return (F(125,117),)*2
 A=max(F(q*(5*i-2*q),3*i*(i-1)) for i in range(2,q+1))
 B=max([F(q,q+1)]+[F(5*(q*i-i+1)-2*q*q,3*i*(i-1)) for i in range(2,q+1)])
 return A,B
def compute(data):
 G=defaultdict(list)
 for d,p in data:
  factors=fac(d);q=max(factors)
  k=d if q<=3 else d//(q**factors[q])
  h=d if q<=100 else k
  a,b=coefficients2(h,d,p)
  G[q].append((k,a,b,d,sum(1<<s for s in fac(k) if s>3)))
 H=0
 S=sorted(G[2]+G[3])
 for i,(d,a,b,*_) in enumerate(S):
  H+=F(1,d)-max([F(1,d*e) for e,x,y,*_ in S[:i] if gcd(d,e,a*y-b*x)==1]+[0])
 print('base',len(S),repr_f(H),flush=True)
 X=Y=Z=0;L=10**16;count=0
 for q,T in sorted(G.items()):
  if q<5 or len(T)<2:continue
  A,B=coeff(q)
  U=V=W=0
  Q=[k*4//gcd(k,4,a+b) for k,a,b,_,_ in T]
  R=[k*6//gcd(k,6,a-2*b) for k,a,b,_,_ in T]
  F13=[k*12//gcd(k,12,b-4*a) for k,a,b,_,_ in T]
  for i,(k,a,b,d,h) in enumerate(T):
   for j in range(i+1,len(T)):
    n,c,f,e,t=T[j]
    count+=1
    r=(h|t).bit_count()
    g=a*f-b*c
    z=gcd(k,n,g)
    u=2*z*5**r*L
    v=3**r*d*e
    ab=B if q<=100 and d==k*q and e==n*q and g%q else A
    u*=ab.numerator; v*=ab.denominator
    U+=(u+v-1)//v
    N=n*k//z
    if lcm(N,Q[i],Q[j],R[i],R[j],24)==24*N:u*=15;v*=24
    elif lcm(N,Q[i],Q[j],F13[i],F13[j],48)==48*N:u*=33;v*=48
    elif lcm(N,R[i],R[j],F13[i],F13[j],72)==72*N:u*=55;v*=72
    elif lcm(N,Q[i],Q[j])==4*N:u*=3;v*=4
    elif lcm(N,R[i],R[j])==6*N:u*=5;v*=6
    elif lcm(N,F13[i],F13[j])==12*N:u*=11;v*=12
    V+=(u+v-1)//v
  X+=U;Y+=V
  if q<23:print(q,len(T),A,B,U//10**10,V//10**10)
 print(count,repr_f(H+F(X,L)),repr_f(H+F(Y,L)))
if __name__=='__main__':
 import sys
 data=dict((p,d) for f in sys.argv[1:] for d,p in json.load(open(f)) if d!=1441440)
 compute([(d,p) for p,d in data.items()])
