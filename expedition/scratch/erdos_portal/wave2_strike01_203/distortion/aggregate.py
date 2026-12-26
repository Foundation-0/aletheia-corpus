from dist2 import *
def slope(a,b,q,r):
 return b*pow(a,-1,r)%r if a%q else r+a*pow(b,-1,r)%r
def local(k,a,b):
 V=[((),1)]
 for q,e in fac(k).items():
  if q==2:continue
  X=[((),1)]
  if q>3:X.append(((q,0,0),-2))
  s=1
  for i in range(1,e+1):
   r=q*s
   x=slope(a,b,q,r)
   X.append(((q,i,x),(3 if q>3 else 1)*(r-s)))
   s=r
  V=[(a+(b,),v*w) if b else (a,v) for a,v in V for b,w in X]
 return V
def cells(k,a,b,mode):
 V=[]
 e=(k&-k).bit_length()-1
 H=mode and (not e or (a+b)%2)
 V.append((0,4))
 if H:V.append((-1,-1))
 t=0
 for i in range(1,e+1):
  r=1<<i
  z=slope(a,b,2,r)
  V.append(((0,i,z),2*r))
  if H:
   V.append(((1,i,z),-r))
   V.append(((2,i,t),r//2))
  t=z
 return V
def aggregate(G,mode=True):
 U=0;L=10**14;M=5**6;nn=0
 for q in sorted(G):
  if q<5:continue
  T=defaultdict(int)
  Y=0
  for k,a,b,d in G[q]:
   e=sum(p>3 for p in fac(k))
   z=(L*5**e+d*3**e-1)//(d*3**e)
   H=cells(k,a,b,mode)
   for i,v in local(k,a,b):
    f=v*(M//5**sum(s>3 for s,_,_ in i))
    for j,w in H:
     key=(i,j)
     Y+=f*w*z*(z+2*T[key])
     T[key]+=z
     nn+=1
  U+=Y
  if q<=43:print(q,len(T),repr_f(F(Y*25,96*M*L*L)))
 print('total',repr_f(F(U*25,96*M*L*L)),nn)
if __name__=='__main__':
 import sys
 G=groups2(json.load(open(sys.argv[1])))
 aggregate(G)
