from templates import *
best={(int(x['n']),int(x['w']),int(x['d'])):int(x['css_k_all']) for x in csv.DictReader(open('results/inventory/thresholds.csv')) if x['locality']=='0'}
previous={}
for x,f,ix,eq,out in get():
 p0,L,mx,mz,rows=f
 w=int(x['w'])
 key=(mx,L,w,len(out))
 if len(out)>4 or (L==8 and w>=7):continue
 if tuple(eq) in previous:continue
 previous[tuple(eq)]=True
 for p in reversed(range((70+L-1)//L,160//L+1)):
  n=L*p
  tg=[next((d for d in range(8,12) if best[n,w,d]<k and (d>=9 or k*d*d>10*n)),0) for k in range(n+1)]
  k=n-2*p*mx
  if (w,n) in ((7,160),(8,150),(6,144)): continue
  if not tg[k] and not tg[min(k+2,n)]:continue
  if tg[k]==11 and w==8 and n>120:continue
  print(x['slug'],p,L,mx,w,len(out),2,90,0)
  print(*tg)
  for row in rows:print(len(row),*[c for c,e in row])
  for b in out:print(*b)
