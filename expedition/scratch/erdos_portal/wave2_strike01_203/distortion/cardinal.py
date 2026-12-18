from dist3 import *
def cardinal(A,E):
 G=groups2(A)
 # choose only revised 5/3 inflation for q≥5 under distortion
 B=sorted(G[2]+G[3])
 H=sum(F(1,x[0])*restrict([x],B[:i]) for i,x in enumerate(B))
 H2=sum(F(1,x[0]) -max([F(1,x[0]*y[0]) for y in B[:i] if pair(x,y)==x[0]*y[0]]+[0]) for i,x in enumerate(B))
 print('base',repr_f(H),repr_f(H2))
 L=10**18
 V=[];C=[]
 for q in sorted(G):
  if q<5:continue
  T=G[q]
  P=[1+sum(1<<s for s in fac(k) if s>3) for k,_,_,_ in T]
  Q=[pair(t,B[0]) for t in T]
  for i,(m,a,b,d) in enumerate(T):
   Y=0
   for j,(n,c,f,e) in enumerate(T):
    z=gcd(m,n,a*f-b*c)
    N=m*n//z
    r=(P[i]|P[j]).bit_count()-1
    u=z*25*5**r*L
    v=d*e*24*3**r
    if lcm(N,Q[i],Q[j])==4*N:u*=3;v*=4
    Y+=(u+v-1)//v
   V.append(F(Y,L))
 W=sorted(V,reverse=True)
 print('tail',repr_f(sum(W)),len(W))
 # tail cost for d>E all primes, cap inflation query
 hi=max(F(5,3)**i/max(E+1,e) for i,e in enumerate([1,5,35,385,5005,85085,1616615,37182145]))
 print('hi',hi)
 m=sum(1 for x in W if x>hi)
 print('threshold',m,'bound',m+int((1-H-sum(W[:m]))/hi),'hunter',m+int((1-H2-sum(W[:m]))/hi))
if __name__=='__main__':
 A=json.load(open('data.json'))
 for E in (5000,10000,20000,30000,40000,50000):
  cardinal([x for x in A if x[0]<=E],E)
