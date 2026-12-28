from parse import *
V={}
for (t,b,r),(l,h) in M.items():V[t,b,r]=h
for q in [2,3]:
 for a in BeautifulSoup(Path('cc').read_text(),'html.parser').select('a.cell-link'):
  z,n,r=map(int,a['href'].split('-')[-3:])
  if z!=q:continue
  v=[int(x.strip('$').replace('{,}','').replace(',','')) for x in a.stripped_strings if '$' in x]
  V[(n,0,r) if q==3 else (0,n,r)]=v[-1]
for i in range(15):
 for j in range(15-i):
  for k in range(5):
   if i+j<=k:V[i,j,k]=1
   if k==0:V[i,j,k]=2**j*3**i
   if i+j==k+1:V[i,j,k]=2 if j else 3
   if i==0 and j<=k*2+1:V[i,j,k]=min(V.get((i,j,k),3),2)
for (t,b,r),(_,hi) in M.items():
 c=min((V.get((i,j,k),999999)*V.get((t-i,b-j,r-k),999999),i,j,k) for i in range(t+1) for j in range(b+1) for k in range(r+1))
 if c[0]<hi:print(t,b,r,hi,c)
