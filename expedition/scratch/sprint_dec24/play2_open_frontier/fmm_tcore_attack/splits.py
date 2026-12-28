import json,math,numpy as np
from fractions import Fraction as F
from collections import Counter
from flint import fmpz_mat
for n in ['444','245','347']:
 D=json.load(open('deliverable/data/q'+n+'.json'))
 H=[]
 for a,b,c in zip(*[D[k] for k in 'UVW']):
  H.append(np.array([int(8*F(i)*F(j)*F(k)) for i in a for j in b for k in c],int))
 H=np.array(H)
 z=np.where((H%8).any(1))[0]
 a,b,c=D['shape'];sh=a*b,b*c,c*a
 def go(ids,d):
  if d==8:
   if ids:yield ids
   return
  X=(H[z]//d)%2
  b={};dep=[]
  e=sum((H[i] for i in ids),np.zeros(len(H[0]),dtype=int))
  for i,row in enumerate(X):
   if not (H[z[i]]%d==0).all():continue
   y=int.from_bytes(np.packbits(row).tobytes(),'big');v=1<<i
   if not y:continue
   while y and y.bit_length() in b:
    a,c=b[y.bit_length()];y^=a;v^=c
   if y:b[y.bit_length()]=(y,v)
   else:dep.append(v)
  y=int.from_bytes(np.packbits((e//d)%2).tobytes(),'big');v=0
  while y and y.bit_length() in b:
   a,c=b[y.bit_length()];y^=a;v^=c
  if y:return
  for w in range(1<<len(dep)):
   t=v
   for i,x in enumerate(dep):
    if w>>i&1:t^=x
   yield from go(ids+[int(j) for i,j in enumerate(z) if t>>i&1],d*2)
 subs=list(go([],1));print(n,len(subs),Counter(map(len,subs)))
 ranks=Counter()
 for ids in subs:
  B=(H[ids].sum(0)//8).reshape(sh)
  r=tuple(fmpz_mat(np.moveaxis(B,i,0).reshape(l,-1).tolist()).rank() for i,l in enumerate(sh))
  ranks[len(ids),r]+=1
  if all(x*2==len(ids) for x in r):print(ids,r)
 print(ranks.most_common(30))
