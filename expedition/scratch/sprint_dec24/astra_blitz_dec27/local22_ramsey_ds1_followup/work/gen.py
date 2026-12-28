import itertools as it
G={}
f=iter(map(int,open("groups").read().split()))
for n in f:
 a=next(f)
 G[n,a]=[[next(f) for y in range(n)] for x in range(n)]
G[3,1]=[[(x+y)%3 for y in range(3)] for x in range(3)]
G[6,1]=[[(x%3+(-1)**(x//3)*(y%3))%3+3*((x//3)^(y//3)) for y in range(6)] for x in range(6)]
G[6,2]=[[(x+y)%6 for y in range(6)] for x in range(6)]
P=list(it.permutations(range(3)))
def mul(x,y):return P.index(tuple(P[x][i] for i in P[y]))
def hom(g):
 n=len(g)
 def expand(h,gens):
  if len(h)==n:
   if len(set(h.values()))>=3:
    yield gens,h
   return
  x=next(i for i in range(n) if i not in h)
  for p in range(6):
   H=h.copy()
   t=gens+[x]
   H[x]=p
   queue=list(H)
   ok=True
   while queue and ok:
    y=queue.pop()
    for z in t:
     u=g[y][z];v=mul(H[y],H[z])
     if u in H:
      if H[u]!=v:ok=False;break
     else:H[u]=v;queue.append(u)
   if ok:yield from expand(H,t)
 seen=set()
 for t,h in expand({0:0},[]):
  k=tuple(sorted(i for i in h if h[i]==0))
  if k not in seen:
   seen.add(k)
   yield t,h
for (n,a),g in G.items():
 if 36%n!=0 or n%3:continue
 for i,(t,h) in enumerate(hom(g)):
  for fix in ([0,3] if n==3 else [0]):
   print(f'{n}_{a}_{i}_{fix}',len(t))
   for x in t:
    print(*(g[x][j%n]+j//n*n if j<36-fix else j for j in range(36)),*P[h[x]],3)
