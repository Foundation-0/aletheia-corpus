from pathlib import Path
from functools import lru_cache
import csv,json,hashlib,glob
def read(name):return list(csv.DictReader(Path("deliverable/"+name+".csv").read_text().splitlines()))
old=[]
for i in (3,11,16,27,32):
 for file in sorted(glob.glob(f'../local{i}_*qldpc*/deliverable/data/codes/*.json')):
  j=json.loads(Path(file).read_bytes())
  n,k,d=map(int,Path(file).stem.split('-')[:3])
  if j['n']!=n or j['k']!=k or j.get('d',j.get('distance',{}).get('d'))!=d:raise ValueError(file)
  old.append((n,k,d,max(map(len,j['checks']['X']+j['checks']['Z']))))
def rank(mat):
 b={}
 for v in mat:
  while v and v.bit_length()in b:v ^=b[v.bit_length()]
  if v:b[v.bit_length()]=v
 return len(b)
dir0=Path(glob.glob('../cloud1_qldpc*/deliverable/data')[0])
x,z=[[int(r[::-1],2) for r in (dir0/('H'+s+'.txt')).read_text().splitlines()]for s in 'XZ']
witness=json.loads((dir0/'logicals.json').read_text())
dx,dz=[sum(1<<q for q in witness['L_'+t]) for t in 'XZ']
if rank(x+[dx])<=rank(x) or rank(z+[dz])<=rank(z) or any((r&dx).bit_count()%2 for r in z) or any((r&dz).bit_count()%2 for r in x):raise ValueError('witnesses')
old.append((126,126-rank(x)-rank(z),min(dx.bit_count(),dz.bit_count()),max(v.bit_count()for v in x+z)))
def items(rows):return [tuple(int(r[s])for s in 'nkdw') for r in rows]
if sorted(items(read('data/prior')))!=sorted(old):raise ValueError('prior input')
b=items(read('data/board'))
print('prior',len(old),'board',len(b))
new=items(read('results/comparison'))
for (N,K,D,W),row in zip(new,read('results/comparison'),strict=True):
 for family,key in ((b,'board_sums'),(b+old,'prior_sums'),(b+old+[a for a in new if a!=(N,K,D,W)],'other_sums')):
  a=[0]*(N+1)
  for n,k,d,w in family:
   if n<=N and d>=D and w<=W:a[n]=max(a[n],k)
  for m in range(2,N+1):a[m]=max(a[m],max(a[i]+a[m-i]for i in range(1,m//2+1)))
  if a[N]!=int(row[key]) or a[N]>=K:raise ValueError((N,key))
 print(N,K,D,W,'ok')
