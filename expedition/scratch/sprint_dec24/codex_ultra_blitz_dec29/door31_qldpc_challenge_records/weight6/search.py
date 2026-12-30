from itertools import combinations, permutations
def shift(edge,i):return tuple(sorted((e+i)%7 for e in edge))
def checks(seq):
 edges=list(combinations(range(7),2))
 S=[(0,a) for a in range(1,7)]
 T=[tuple(sorted(x)) for x in zip(seq,seq[1:]+seq[:1])]
 X=[[edges.index(shift(e,i)) for e in S] for i in range(7)]
 Z=[[edges.index(shift(e,i)) for e in T] for i in range(7)]
 return X,Z
def orders(H,G):
 synd=[sum(1<<i for i,row in enumerate(G) if q in row) for q in range(21)]
 for p in permutations(range(6)):
  if p[0]>p[1] or p[4]>p[5]:continue
  sy=set(synd)
  good=True
  for row in H:
   v=0
   for l,j in enumerate(p[:4]):
    v^=synd[row[j]]
    if l>=1:
     if v==0 or v in sy: good=False;break
     sy.add(v)
   if not good: break
  if good:
   for a,b in permutations(p[:2]):
    for e,f in permutations(p[-2:]):yield (a,b,*p[2:4],e,f)
def feasible(X,Z,p,q):
 for z in Z:
  count=0
  for x in X[0]:
   if x in z:
    tx=p.index(X[0].index(x));tz=q.index(z.index(x))
    if tx==tz:return False
    count+=tx<tz
  if count%2:return False
 return True
def test(seq):
 X,Z=checks(seq)
 a=list(orders(X,Z))
 b=list(orders(Z,X))
 print(seq,len(a),len(b))
 for p in a:
  for q in b:
   if feasible(X,Z,p,q):
    print(p,q);return X,Z,p,q
if __name__=='__main__':
 for seq in [[1,3,2,6,4,5],[1,3,4,5,2,6],[1,5,2,3,4,6]]:
  test(seq)
