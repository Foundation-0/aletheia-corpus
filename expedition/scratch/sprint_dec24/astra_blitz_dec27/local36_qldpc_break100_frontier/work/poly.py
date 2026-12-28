from hunt import *
from collections import Counter
from random import Random
import itertools
def prod(a,b):
 v=set()
 for i in a:
  for j in b:
   v^={tuple(x+y for x,y in zip(i,j))}
 return v
def neg(a):return {tuple(-x for x in i)for i in a}
def get(t,s):
 _,c,f,m,_=data(t,0)
 H=[[set()for _ in range(c)] for _ in f[s]]
 for i,row in enumerate(f[s]):
  for j,v in row:H[i][j]={tuple(v)}
 return H
def reduce(H,w,seed=0):
 rng=Random(seed)
 H=[[a.copy()for a in row] for row in H]
 n=len(H)
 c=len(H[0])
 piv=[]
 res=w[:]
 for i in range(n):
  opt=[(r,j) for r in range(i,n)for j in range(c) if len(H[r][j])==1]
  if not opt:break
  r,j=rng.choice(opt)
  H[r],H[i]=H[i],H[r]
  piv.append(j)
  a=neg(H[i][j])
  H[i]=[prod(a,b) for b in H[i]]
  for k in [*range(n),n]:
   if k==i:continue
   row=H[k] if k<n else res
   v=row[j]
   if v:row[:]=[a^prod(v,b) for a,b in zip(row,H[i])]
 return H,res,piv
z=[(0,[0,0,0,0]),(2,[0,0,0,0]),(2,[2,1,0,0]),(3,[0,0,0,0]),(4,[0,0,0,0]),(4,[2,1,0,0]),(5,[0,0,0,0]),(6,[2,2,-1,1]),(11,[0,0,0,0]),(12,[2,1,0,0]),(13,[2,2,0,0]),(14,[2,2,-1,1]),(16,[2,2,0,0])]
w=[set()for i in range(24)]
for i,a in z:w[i].add(tuple(a))
if __name__=='__main__':
 H=get(984,'Z')
 lens=Counter()
 for seed in range(250):
  R,res,pivs=reduce(H,w,seed)
  lens[len(pivs)]+=1
  if len(pivs)==len(H):
   print('all',seed, [a for a in res if a]);break
  if seed<2:
   print(len(pivs),[[b for b in row if b]for row in R[len(pivs):]],[a for a in res if a])
 print(lens)
