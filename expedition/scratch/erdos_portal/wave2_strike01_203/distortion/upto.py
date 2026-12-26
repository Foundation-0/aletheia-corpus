from indices import *
import json,sys
def sieve(n):
 l=bytearray([1])*(n+1)
 for p in range(2,isqrt(n)+1):
  if l[p]:l[p*p::p]=bytes((n-p*p)//p+1)
 for p in range(5,n+1):
  if l[p]:
   d=p-1
   for q,e in fac(d).items():
    for _ in range(e):
     u=d//q
     if pow(2,u,p)==pow(3,u,p)==1:d=u
     else:break
   yield d,p
if __name__=='__main__':
 n=int(sys.argv[1])
 A=list(sieve(n));print(len(A));json.dump(A,open('upto'+str(n)+'.json','w'))
