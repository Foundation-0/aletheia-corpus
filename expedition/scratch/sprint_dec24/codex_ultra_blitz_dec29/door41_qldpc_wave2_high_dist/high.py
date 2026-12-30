"""Additional rank screen for paired-site contractions on high distance parents."""
import itertools,json,sys
from pathlib import Path
def piv(rows):
 b={};keep=[]
 for x in rows:
  y=x
  while x:
   j=x.bit_length()-1
   if j not in b:
    b[j]=x
    keep.append(y);break
   x^=b[j]
 return keep
def bits(row):
 return sum(1<<j for j in row)
def screen(slug):
 a=json.loads(Path('official/codes/'+slug+'.json').read_bytes())
 x,z=[[bits(r)for r in a['checks'][s]]for s in 'XZ']
 n=a['n'];w=max(r.bit_count()for r in x+z)
 for name,X,Z in [('X',x,z),('Z',z,x)]:
  rank=len(piv(Z))
  pool=set(Z)
  pool.update(u^v for u,v in itertools.combinations(Z,2) if (u^v).bit_count()<=w)
  pool=sorted(pool,key=lambda v:(v.bit_count(),v))
  good=[]
  for p,q in itertools.combinations(range(n),2):
   A,B=1<<p,1<<q
   if len(piv([r for r in pool if bool(r&A)==bool(r&B)]))>=rank-1:
    good.append((p,q))
  print(slug,name,w,len(pool),len(good),good[:4],flush=True)
  if good:Path('pairs',slug+'-'+name+'.json').write_text(json.dumps(good))
for slug in sys.argv[1:]:screen(slug)
