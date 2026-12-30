from high import bits,piv
from pathlib import Path
import json,itertools,ctypes
def setup(x,z,n):
 a=[(r>>j)&1 for r in x+z for j in range(n)]
 A=(ctypes.c_int*len(a))(*a)
 return lambda cap,p=-1,q=-1:lib.test(n,cap,p,q,len(x),len(z),A)
lib=ctypes.CDLL('./pairtest.so')
for file in sorted(Path('pairs').glob('*.json')):
 slug,c=file.stem.rsplit('-',1)
 a=json.loads(Path('official/codes/'+slug+'.json').read_bytes())
 x,z=[[bits(r)for r in a['checks'][s]]for s in (c,'Z' if c=='X' else 'X')]
 n=a['n'];d=a['distance']['d'];w=max(r.bit_count()for r in x+z)
 badx,badz=setup(x,z,n),setup(z,x,n)
 pool=set(z)
 pool.update(u^v for u,v in itertools.combinations(z,2) if (u^v).bit_count()<=w)
 pool=sorted(pool,key=lambda v:(v.bit_count(),v))
 candidates=json.loads(file.read_text())
 tested=passed=0
 for p,q in candidates:
  tested+=1
  if badz(d,p,q) or badx(d+1,p,q):continue
  passed+=1
  def drop(r):return (r&((1<<q)-1))|((r>>(q+1))<<q)
  X=piv([drop(r)^(((r>>q)&1)<<p)for r in x])
  Z=piv([drop(r)for r in pool if not ((r>>p^r>>q)&1)])
  if n-1-len(X)-len(Z)!=a['k']:continue
  if setup(X,Z,n-1)(d-1) or setup(Z,X,n-1)(d-1):continue
  hit=f"{n-1}-{a['k']}-{d}-w{w}-{slug}-{c}-{p}-{q}"
  print('hit',hit,flush=True)
  def rr(l):return [[i for i in range(n-1)if r>>i&1]for r in l]
  Path('long',hit+'.json').write_text(json.dumps(dict(X=rr(X if c=='X' else Z),Z=rr(Z if c=='X' else X))))
  break
 print(slug,c,len(candidates),tested,passed,flush=True)
