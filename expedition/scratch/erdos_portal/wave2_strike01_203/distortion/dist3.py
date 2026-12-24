from dist2 import *
def simple(G,h=2):
 B=sorted(G[2]+G[3])
 H=sum(F(1,x[0])*restrict([x],B[:i]) for i,x in enumerate(B))
 H2=sum(F(1,x[0]) -max([F(1,x[0]*y[0]) for y in B[:i] if pair(x,y)==x[0]*y[0]]+[0]) for i,x in enumerate(B))
 print('base',repr_f(H),repr_f(H2))
 U=V=W=0;L=10**14
 for q in sorted(G):
  if q<5:continue
  T=G[q]
  P=[1+sum(1<<s for s in fac(k) if s>3) for k,_,_,_ in T]
  R={};Y=Z=C=0
  # h=2 independent of p=5,7, forced loss min 1/4 or 1/6 or both
  Q=[[pair(t,x) for x in B[:2]] for t in T]
  for i,(m,a,b,d) in enumerate(T):
   for j in range(i,len(T)):
    n,c,f,e=T[j]
    z=gcd(m,n,a*f-b*c)
    N=m*n//z
    r=(P[i]|P[j]).bit_count()-1
    # P=1 for empty? prod shifts multiplies powers not OR, fix!
    u=z*(1+(i!=j))*25*5**r*L
    v=d*e*24*3**r
    Y+=(u+v-1)//v
    if lcm(N,Q[i][0],Q[j][0])==4*N:u*=3;v*=4
    Z+=(u+v-1)//v
    if lcm(N,Q[i][1],Q[j][1])==6*N:u*=5;v*=6
    C+=(u+v-1)//v
  U+=Y;V+=Z;W+=C
  if q<=47:print(q,*[x//10**8 for x in (Y,Z,C,U,V,W)])
 print('final',*[x//10**8 for x in (U,V,W)])
if __name__=='__main__':
 import sys
 G=groups2(json.load(open(sys.argv[1])))
 simple(G)
