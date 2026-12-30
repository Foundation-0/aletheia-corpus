from math import factorial,prod
from itertools import permutations
from collections import Counter
def val(x,p):
 if not x:return 1000
 v=0
 while x%p==0:v+=1;x//=p
 return v
def go(n):
 # signed relative sum polynomial via permutation DP
 b=4 if n<=8 else 5
 D={0:{0:1}}
 for i in range(n):
  B={}
  for mask,h in D.items():
   for j in range(n):
    if mask>>j&1:continue
    u=B.setdefault(mask|1<<j,{})
    # encode histogram in 4-bit chunks
    z=1<<(4*(i+j))
    sg=(-1)**((mask>>j).bit_count())
    for k,v in h.items():
     u[z+k]=u.get(z+k,0)+sg*v
  D=B
  print(n,i,sum(map(len,D.values())),flush=True)
 return next(iter(D.values()))
if __name__=='__main__':
 for n in range(9,14):
  h=go(n)
  print('nonzero',sum(bool(x) for x in h.values()),flush=True)
