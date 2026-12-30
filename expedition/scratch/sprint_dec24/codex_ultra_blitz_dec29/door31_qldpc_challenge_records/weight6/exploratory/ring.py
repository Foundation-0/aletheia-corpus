from itertools import permutations
def ring(m,a,b,order='aba'):
 edge=lambda v:v%m
 chord=lambda v:m+v%m
 spoke=lambda v:2*m+v%m
 x=[[edge(i),edge(i-a),chord(i),chord(i-b),spoke(i)] for i in range(m)]
 z=[]
 for i in range(m):
  q=i
  r=[spoke(i)]
  for t in order:
   r.append(edge(q) if t=='a' else chord(q))
   q+=a if t=='a' else b
  r.append(spoke(q))
  z.append(r)
 return x,z
def test(m,H,G):
 gs=[[j for j,row in enumerate(G) if i in row] for i in range(3*m)]
 seen={}
 def add(pattern):
  a=b=data=0
  for t,q in pattern:
   data^=1<<q
   for i in gs[q]:
    if t<G[i].index(q):a^=1<<i
    else:b^=1<<i
  if a==0:a,b=b,0
  prev=seen.setdefault((a,b),data)
  if (a,b)==(0,0):return True
  return prev^data
 for x in range(3*m):
  for t in [-1,*[G[i].index(x) for i in gs[x]]]:
   if add([(t,x)]):return False
 for row in H:
  for j in (2,3):
   if add(list(enumerate(row))[:j]):return False
 return True
def hunt(m,a,b,order):
 x,z=ring(m,a,b,order)
 for block in (x,z):
  if any(len(set(row))!=5 for row in block):return
  synd={sum(1<<j for j,row in enumerate(block) if i in row) for i in range(3*m)}
  if len(synd)!=3*m or 0 in synd:return
 for p in permutations(range(5)):
  for q in permutations(range(5)):
   if any(len(set(row)&set(x[0])) not in (0,2) for row in z):return
   ok=True
   for row in z:
    timing=[p.index(x[0].index(i))-q.index(row.index(i)) for i in set(row)&set(x[0])]
    if timing and timing[0]*timing[1]<=0:ok=False;break
   if not ok:continue
   H=[[r[i] for i in p] for r in x]
   G=[[r[i] for i in q] for r in z]
   if test(m,H,G) and test(m,G,H):return p,q,H,G
if __name__=='__main__':
 for b in [2,3,4,-3,-4,-5]:
  for order in ('aba','aab','baa'):
   out=hunt(13,1,b,order)
   print(b,order,out and out[:2],flush=True)
