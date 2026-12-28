from poly import *
def probe(seed,i,j):
 H=get(984,'Z')
 R,res,piv=reduce(H,w,seed)
 if len(piv)!=10 or i in piv or j in piv:return
 test=[set()for _ in w]
 test[i]=R[-1][j]
 test[j]=R[-1][i]
 for q,r in zip(piv,R):
  test[q]=prod(r[i],test[i])^prod(r[j],test[j])
 def dot(row):
  acc=set()
  for a,b in zip(test,row):acc^=prod(a,b)
  return acc
 assert all(not dot(r) for r in H)
 return dot(w),test
alpha,pr=probe(1,0,5)
print(sorted(alpha))
print('terms',sum(map(len,pr)))
def normalize(poly):
 return sorted(tuple(x-y for x,y in zip(e,min(poly))) for e in poly)
best=sum(map(len,pr))
for seed in range(150):
 R,res,pivs=reduce(get(984,'Z'),w,seed)
 if len(pivs)!=10:continue
 for i,j in itertools.combinations([q for q in range(24)if q not in pivs],2):
  d=prod(res[i],R[-1][j])^prod(res[j],R[-1][i])
  if not d or normalize(d)!=normalize(alpha):continue
  cost=sum(len(prod(r[i],R[-1][j])^prod(r[j],R[-1][i]))for r in R[:-1])+len(R[-1][i])+len(R[-1][j])
  if cost<best:best=cost;print('new',best,seed,i,j);_,pr=probe(seed,i,j)
dot=set()
for a,b in zip(w,pr):dot^=prod(a,b)
adj=[x-y for x,y in zip(min(alpha),min(dot))]
y=[(i,[a+b for a,b in zip(e,adj)])for i,r in enumerate(pr)for e in sorted(r)]
print(y)
Path('probe.json').write_text(json.dumps(y))
