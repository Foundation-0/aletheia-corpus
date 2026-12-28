from pathlib import Path
import math
def quad(n,v):
 p=11 if n==11 or v==80 else 13
 if v==73: base=[0,2,10,24,25,29,36,42,45]
 if v==80: base=[0,1,12,16,18,25,39,44,47]
 if v==91: base=[0,1,6,10,23,26,34,41,53,55]
 f=Path(f'alg/q{n}.{v}')
 a=[list(map(int,r.split())) for r in f.read_text().split('M ')[-1].splitlines()[1:]]
 if v==80:a.pop()
 for mul in range(1,v):
  if math.gcd(mul,v)!=1:continue
  for off in base:
   b=sorted((mul*(x-off))%v for x in base)
   w=[]
   for row in a:
    for y in row:
     r=sorted(((x-y)%(p*v) for x in row),key=lambda x:x%v)
     if [x%v for x in r]==b:
      w.append([x//v for x in r]);break
   if len(w)!=len(a):continue
   j=pow(w[1][1]-w[0][1],-1,p)
   slope=[(u-t)*j%p for t,u in zip(w[0],w[1])]
   for c in range(1,p):
    if all([(z*(c*z+r[1]-c))%p for z in slope]==r for r in w):
     return [p,v,c,mul,off],b,slope,[(r[1]-c)%p for r in w]
 raise ValueError(f)
if __name__=='__main__':
 for n,v in [(11,91),(12,91),(13,73),(12,80)]:print(n,v,quad(n,v))
