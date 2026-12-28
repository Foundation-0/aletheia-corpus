from trades import *
def bases(H,w):
 n=len(H)
 syn=[sum(1<<i for i,row in enumerate(H) if j in row)for j in range(w)]
 C=[]
 for r in comb(range(w),5):
  u=0
  for j in r:u^=syn[j]
  if not u and all(len(set(r)&s)<=2 for s in H):C.append(set(r))
 cap=[2 if x.bit_count()==3 else 3 for x in syn]
 deg=[0]*w
 rows=[]
 for j in range(w):rows.append({i for i,r in enumerate(C) if j in r})
 def dfs(sel,avail,bad):
  if len(sel)==n:
   if min(deg)==2:yield [C[i] for i in sel]
   return
  deficits=sum(max(0,2-x) for x in deg)
  if deficits>(n-len(sel))*5:return
  opts=min((rows[j]&avail for j,x in enumerate(deg) if x<2),key=len,default=avail)
  avail=avail.copy()
  for i in opts:
   avail.remove(i)
   more=avail.copy()
   extra=bad
   for j in C[i]:
    deg[j]+=1
    if deg[j]>cap[j]:extra+=1
    if deg[j]==3:more-=rows[j]
   if extra<=2:
    if extra==2:
     for j,x in enumerate(deg):
      if x==2 and cap[j]==2:more-=rows[j]
    yield from dfs(sel+[i],more,extra)
   for j in C[i]:deg[j]-=1
 yield from dfs([],set(range(len(C))),0)
if __name__=='__main__':
 for t in (984,154,940):
  T,w=raw(t)
  for H in T:
   a=list(itertools.islice(bases(H,w),500))
   print(t,len(a),flush=True)
   print(collections.Counter(expr([H,U],w)[2] for U in a[:15]))
