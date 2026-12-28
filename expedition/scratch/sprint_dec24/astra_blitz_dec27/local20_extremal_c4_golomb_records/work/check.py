from collections import Counter
from itertools import combinations
import glob
def read(g):
 b=g.strip()
 n= b[0]-63 if b[0]!=126 else (b[2]-63)*64+b[3]-63
 adj=[set() for i in range(n)]
 k=0
 b=b[1 if n<63 else 4:]
 for i in range(n):
  for j in range(i):
   if (b[k//6]-63)>>(5-k%6)&1:
    adj[i].add(j)
    adj[j].add(i)
   k+=1
 return adj
def examples(n):
 for f in sorted(glob.glob(f'iter*/n{n}.g6'),reverse=True):
  yield from open(f,'rb')
def weight(g):
 return sum((x-63).bit_count() for x in g.strip()[4:])
a=read(open('ae.g6','rb').readlines()[4])
for i in [45,48,51,101,104,105]:print(i,sorted(a[i]))
for i in range(9):
 print([[next(x%9 for x in a[9*i+j] if x//9==9+k) for j in range(9)] for k in range(3)])
for i in (5,11):
 print(i,[sorted(x%9 for x in a[9*i+j] if x//9==i) for j in range(9)])
for k in range(18):
 g=[(i,j) for i in range(9) for j in range(i) if j+9*k in a[i+9*k]]
 print(k,len(g),[(i,j) for i,j in g if ((i%3==j%3 or i//3==j//3)==(k<9))])
