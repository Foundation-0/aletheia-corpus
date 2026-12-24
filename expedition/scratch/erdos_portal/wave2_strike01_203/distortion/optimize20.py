from dist3 import *
def weights(A):
 G=groups2(A);B=sorted(G[2]+G[3])
 H=sum(F(1,x[0])*restrict([x],B[:i]) for i,x in enumerate(B))
 H2=sum(F(1,x[0]) -max([F(1,x[0]*y[0]) for y in B[:i] if pair(x,y)==x[0]*y[0]]+[0]) for i,x in enumerate(B))
 L=10**16
 W=[]
 for q in sorted(G):
  if q<5:continue
  T=G[q]
  P=[1+sum(1<<s for s in fac(k) if s>3) for k,_,_,_ in T]
  Q=[pair(t,B[0]) for t in T]
  for i,(m,a,b,d) in enumerate(T):
   R=Counter()
   for j,(n,c,f,e) in enumerate(T):
    z=gcd(m,n,a*f-b*c)
    N=m*n//z
    r=(P[i]|P[j]).bit_count()-1
    u=z*L
    v=d*e
    if lcm(N,Q[i],Q[j])==4*N:u*=3;v*=4
    R[r]+=(u+v-1)//v
   W.append(dict(R))
 return H,H2,W,L
def cardinal(B,E,delta):
 H,H2,W,L=B
 D=100-delta
 C=100**2
 hi=max(F(100,D)**i/max(E+1,e) for i,e in enumerate([1,5,35,385,5005,85085,1616615,37182145]))
 Z=[(C*sum(v*100**r//D**r+1 for r,v in T.items()))//(4*D*delta)+1 for T in W]
 T=[x for x in Z if x*hi.denominator>L*hi.numerator]
 m=len(T)
 print('delta',delta,'threshold',m,'bound',m+int((1-H-F(sum(T),L))/hi),'hunter',m+int((1-H2-F(sum(T),L))/hi))
if __name__=='__main__':
 A=[x for x in json.load(open("data.json")) if x[0]<=20000]
 B=weights(A)
 for delta in range(15,41):cardinal(B,20000,delta)
