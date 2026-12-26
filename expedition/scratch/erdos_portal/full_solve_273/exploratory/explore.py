from math import prod, isqrt
from functools import cache
@cache
def prime(n):
 if n%2==0:return n==2
 return n>=3 and all(n%i for i in range(3,isqrt(n)+1,2))
def compute(steps,B=10**15):
 # fixed-point exploratory estimate in units of 10^-6
 D=[(1,B)]
 accum=0
 for p,a,t in steps:
  if p>3:
   N={}
   ds={}
   for m,w in D:
    if m%2:continue
    n=sum(p**(a-j) for j in range(1,a+1) if prime(p**j*m+1))
    if n: ds[m]=n
   # zeta
   N=ds.copy()
   for r,_,_ in steps:
    if r==p:break
    for m,w in D:
     if m%r==0:N[m]=N.get(m,0)+N.get(m//r,0)
   def loss(t):
    return sum(max(0,N.get(m,0)-t*p**(a-1))*w for m,w in D)//((p-t)*p**(a-1))
   print(p,len(D),[loss(s)*10**6//B for s in range(0,p,max(1,p//10))],t,loss(t)*10**6//B)
   accum+=loss(t)
   print('  total',accum*10**6//B)
  else:
   accum+=sum(B//(m*p**i) for i in range(1,a+1) for m,w in D if m*p**i>=4 and prime(m*p**i+1))
  D=sorted((m*p**i,w*k//((p-t)*p**(max(i,1)-1)*v)) for m,w in D for i,k,v in [(0,p-t-1,1)]+[(i,p-1,p)for i in range(1,a)]+[(a,1,1)] if w*k>=((p-t)*p**(max(i,1)-1)*v))
if __name__=='__main__':
 compute([(2,12,0),(3,7,0),(5,5,1),(7,4,2),(11,3,3),(13,3,4),(17,2,5),(19,2,6),(23,2,7),(29,1,9)],10**10)
