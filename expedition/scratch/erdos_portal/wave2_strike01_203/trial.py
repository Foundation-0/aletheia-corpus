from dist2 import *
def trial(G):
 base=sorted(G[2]+G[3])
 U=sum(F(1,x[0])*restrict([x],base[:i]) for i,x in enumerate(base))
 print('base',repr_f(U))
 L=10**16
 R=[]
 for q,T in sorted(G.items()):
  if q<5:continue
  P=[sum(1<<s for s in fac(k) if s>3) for k,_,_,_ in T]
  Q=[[pair(t,x) for x in base[:3]] for t in T]
  D=Counter();C=Counter()
  for i,(m,a,b,d) in enumerate(T):
   for j in range(i,len(T)):
    n,c,f,e=T[j]
    z=gcd(m,n,a*f-b*c)
    N=m*n//z
    r=(P[i]|P[j]).bit_count()
    u=z*(1+(i!=j))*L
    v=d*e
    if lcm(N,Q[i][0],Q[j][0])==4*N:
     if lcm(N,Q[i][1],Q[j][1],4*N,24)==24*N:u*=15;v*=24
     else:u*=3;v*=4
    elif lcm(N,Q[i][1],Q[j][1])==6*N:u*=5;v*=6
    elif lcm(N,Q[i][2],Q[j][2])==10*N:u*=9;v*=10
    C[r]+=(u+v-1)//v
    if i==j:D[r]+=(u+v-1)//v
  R.append((q,C,D))
 for J in [25,30,35,40,45,50]:
  H=U
  for q,C,D in R:
   delta=F(J,100)
   A=sum(F(x,L)*(1/(1-delta))**r for r,x in C.items())
   B=sum(F(x,L)*(1/(1-delta))**r for r,x in D.items())
   t=max(F(i,q)-delta for i in [q])
   c=max(F(i,q)-delta for i in [q])
   ratio=max((F(i,q)-delta)/(1-delta)/F(i*(i-1),q*q) for i in range(max(2,q*J//100),min(q,q*J//50+2)+1)) if q<=100 else 1/((4*delta-2*F(1,q)-1*F(1,q*q)/delta)*(1-delta))
   cost=min(A/(4*delta*(1-delta)),(A-B)*ratio)
   if J==35 and q<=43: print(q,*map(repr_f,(A,B,cost)))
   H+=cost
  print('trial',J,repr_f(H))
if __name__=='__main__':
 import sys
 G=groups2(json.load(open(sys.argv[1])))
 trial(G)
