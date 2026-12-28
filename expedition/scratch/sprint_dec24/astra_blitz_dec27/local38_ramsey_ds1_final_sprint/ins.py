import glob,itertools
for file in glob.glob('*_[0-9]*')+['5-6.1']:
 rows=open(file).read().splitlines()
 V=set(range(len(rows)))
 def cl(C,d):
  if d==0:return 1
  C=C.copy();s=0
  while len(C)>=d:
   x=C.pop()
   s+=cl(C&G[x],d-1)
  return s
 print(file,end=' ')
 for c in sorted(set(rows[0])-{'.'}):
  G=[{i for i,z in enumerate(r) if z==c} for r in rows];n=2
  while cl(V,n):n+=1
  print(c,n-1,max(len(G[x]&G[y]) for x,y in itertools.combinations(V,2)),end=' / ')
 print()
