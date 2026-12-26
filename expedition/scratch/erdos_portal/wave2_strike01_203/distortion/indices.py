from math import gcd,isqrt
from fractions import Fraction
def fac(n):
 r={}
 i=2
 while i*i<=n:
  while n%i==0:
   r[i]=r.get(i,0)+1;n//=i
  i+=1
 if n>1:r[n]=1
 return r
def primes(E):
 seen=1
 for d in range(1,E+1):
  v=(1<<d)-1
  n=gcd(v,pow(3,d,v)-1)
  while (k:=gcd(n,seen))>1:n//=k
  if n>1:
   seen*=n
   for p in fac(n):yield d,p
if __name__=='__main__':
 import sys
 data=list(primes(int(sys.argv[1])))
 print('count',len(data),'largest',max(p for _,p in data))
 import json
 with open('data.json','w') as f:json.dump(data,f)
