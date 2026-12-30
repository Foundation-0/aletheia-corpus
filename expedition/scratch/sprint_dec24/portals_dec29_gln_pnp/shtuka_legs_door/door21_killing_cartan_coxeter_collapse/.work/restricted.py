from math import prod,comb,factorial
from collections import Counter
def val(x,p):
 if not x:return 9999
 if p==2:return (x&-x).bit_length()-1
 a=0
 while x%p==0:a+=1;x//=p
 return a
def move(T,p,k,typ):
 # keys t: ambient polar, start remove last coord 
 mod=p**k
 B={((),a[:i]+a[i+1:],j):x%mod for a,x in T.items() if x%mod for i,j in enumerate(a)}
 rank=len(next(iter(T)))
 for l in range(rank-1):
  V={}
  for (done,t,z),c in B.items():
   for i,j in enumerate(t):
    if i and j==t[i-1]:continue
    rest=t[:i]+t[i+1:]
    for h in range(max(0,done[-1]-j) if done else 0,z+1):
     if rest and j+h>rest[0]+z-h:break
     if typ=='A' and not rest and h!=z:continue
     x=c*comb(j+h,h)*(-1)**h%mod
     if not x:continue
     slot=(done+(j+h,),rest,z-h)
     V[slot]=(V.get(slot,0)+x)%mod
  B={t:x for t,x in V.items() if x}
  if len(B)>10000:print('stage',l,len(B),flush=True)
 return {done+(z,):x*2**z%mod for (done,_,z),x in B.items() if x*2**z%mod}
def load(n):
 D={0:{0:1}}
 for i in range(n):
  B={}
  for mask,h in D.items():
   for j in range(n):
    if mask>>j&1:continue
    u=B.setdefault(mask|1<<j,{})
    z=1<<(4*(i+j))
    sg=(-1)**((mask>>j).bit_count())
    for k,v in h.items():u[z+k]=u.get(z+k,0)+sg*v
  D=B
 H={}
 for z,c in next(iter(D.values())).items():
  if c:
   counts=[(z>>(4*i))&15 for i in range(2*n-1)]
   H[tuple(i for i,k in enumerate(counts) for j in range(k))]=c*prod(map(factorial,counts))
 return H
def ambient(H,typ):
 return {b:c*prod(map(factorial,b)) for t,c in H.items() for b in [tuple(2*(i+(typ=='B')) for i in t)]}
if __name__=='__main__':
 for n in range(3,11):
  H=load(n)
  for typ in 'BD':
   T=ambient(H,typ)
   v=min(val(c,2) for c in T.values())
   T={a:c>>v for a,c in T.items()}
   print(n,typ,v,flush=True)
   for k in range(1,13):
    U=move(T,2,k,typ)
    if U:print('hit',k-1+v,len(U),next(iter(U)),flush=True);break
