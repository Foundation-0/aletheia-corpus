import json, itertools as it
from math import gcd
for file in ['projections/z268_shear.json','projections/z277_shear.json']:
 d=json.load(open(file))
 for k in ['U','W']:
  rows=d[k] if k=='U' else [[*v[::2],*v[1::2]]for v in d[k]]
  n=len(rows[0])//2
  dirs=set()
  for v in rows:
   a,b=v[:n],v[n:]
   for x,y in zip(a,b):
    if x or y:
     if all(x*j==y*i for i,j in zip(a,b)):
      g=gcd(x,y)*(1 if x>0 or (x==0 and y>0) else -1)
      dirs.add((x//g,y//g))
     break
  print(k,n,dirs)
  for h in [0,1,-1]:
   rv=set(tuple(z) for r in rows for z in [r[:n],[r[i+n]+h*r[i] for i in range(n)]])
   q=[v for v in it.product(range(-1,2),repeat=n) if v>tuple([0]*n) and all(abs(sum(map(int.__mul__,v,t)))<2 for t in rv)]
   print(h,len(q))
