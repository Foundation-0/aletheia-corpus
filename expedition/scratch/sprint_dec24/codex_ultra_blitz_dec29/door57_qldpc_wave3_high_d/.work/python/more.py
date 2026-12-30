from diag import *
best={(int(x['n']),int(x['w']),int(x['d'])):int(x['css_k_all']) for x in csv.DictReader(open('results/inventory/thresholds.csv')) if x['locality']=='0'}
seen=collections.Counter()
for x,f,ix,eq,out in get_more():
 p0,L,mx,mz,rows=f
 w=int(x['w'])
 key=(mx,L,w,len(out),tuple(a for a,v in out))
 if seen[key]>= (1 if len(out)>=5 else 4):continue
 seen[key]+=1
 for p in reversed(range((65+L-1)//L,160//L+1)):
  n=L*p
  if w==8 and L==8 and n>=104 and len(out)>=6:continue
  if w==7 and L==8 and n>128:continue
  if w==8 and L==10 and n==150:continue
  if w==6 and n==144:continue
  if w==7 and n==128:continue
  tg=[next((d for d in range(8,12) if best[n,w,d]<k and (d>=9 or k*d*d>10*n)),0) for k in range(n+1)]
  k=n-2*p*mx
  if not tg[k] and not tg[min(k+4,n)]:continue
  v=[[u*(p//math.gcd(p,a))%p for u in b] for a,b in out if math.gcd(p,a)>1]
  if not v:continue
  print(x['slug'],p,L,mx,w,len(v),3 if len(v)<6 else 0,180,0)
  print(*tg)
  for row in rows:print(len(row),*[c for c,e in row])
  for b in v:print(*b)
