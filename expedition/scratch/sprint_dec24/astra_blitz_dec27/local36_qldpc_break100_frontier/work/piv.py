from poly import *
for t,s,seed in [(984,'X',192),(984,'Z',26),(210,'X',11),(210,'Z',11)]:
 H=get(t,s)
 n=len(H)
 c=len(H[0])
 rng=Random(seed)
 steps=[]
 for i in range(n-1):
  r,j=rng.choice([(r,j) for r in range(i,n)for j in range(c) if len(H[r][j])==1])
  steps.append((r,j))
  H[r],H[i]=H[i],H[r]
  a=neg(H[i][j])
  H[i]=[prod(a,b) for b in H[i]]
  for k in range(i+1,n):
   row=H[k]
   v=row[j]
   row[:]=[a^prod(v,b)for a,b in zip(row,H[i])]
 print(t,s,steps)
