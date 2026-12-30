from templates import *
import os
fast=int(os.environ.get('FAST','1'))
best={(int(x['n']),int(x['w']),int(x['d'])):int(x['css_k_all'])for x in csv.DictReader(open('results/inventory/thresholds.csv')) if x['locality']=='0'}
seen=set()
for x,f,ix,eq,out in get():
 p0,L,mx,mz,rows=f
 w=int(x['w'])
 key=(mx,L,w,len(out))
 if fast and key in seen: continue
 seen.add(key)
 for p in reversed(range((70+L-1)//L,160//L+1)):
  n=L*p
  tg=[next((d for d in range(8,12) if best[n,w,d]<k and (d>=9 or k*d*d>10*n)),0) for k in range(n+1)]
  k=n-2*p*mx
  if fast and not tg[k] and not tg[min(k+4,n)]:continue
  print(x['slug'],p,L,mx,w,len(out),os.environ.get('BAD','0'),os.environ.get('ROUNDS','120'),os.environ.get('NMAX','0'))
  print(*tg)
  for row in rows:print(len(row),*[c for c,e in row])
  for b in out:print(*b)
