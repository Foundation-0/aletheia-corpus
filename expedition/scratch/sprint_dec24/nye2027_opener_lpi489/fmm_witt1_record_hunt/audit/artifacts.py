from collections import Counter
from pathlib import Path
import sys,json,glob,hashlib,gzip
sys.path.insert(0,'.')
from literature import verify
def load(f):return json.load(open(f))
def terms(f):return [list(map(int,l.split())) for l in open(f).readlines()[1:]]
def bits(t):return [[sum((x%2)<<i for i,x in enumerate(v)) for v in row] for row in t]
def expand(t,d):return [[[x>>i&1 for i in range(n)] for x,n in zip(row,d)] for row in t]
def bag(t):return Counter(map(tuple,t))
def xor(a,b,k):
 z=a.copy();z[k]^=b[k];return z
def merge(a,b,c):return any(xor(a,b,k)==c and all(a[h]==b[h] for h in range(3) if h!=k) for k in range(3))
def flip(a,b,x,y):
 return any(a[k]==b[k] and bag([xor(a,b,h),xor(b,a,3-k-h)])==bag([x,y]) for k in range(3) for h in range(3) if k!=h)
std=[[1<<(5*i+j),1<<(5*j+k),1<<(5*i+k)] for i in range(5) for j in range(5) for k in range(5)]
def state(f):return std if f=='standard' else terms('drop/'+f)
for pat in ['bridges/*json','descent/path.json','drop/bridges/*.json','drop/tight_paths/*.json','drop/compressed_paths/*.json','drop/paths/*.json','drop/scheduled/*.json']:
 for f in sorted(glob.glob(pat)):
  x=load(f);d=x.get('shape',[5]*3);m,n,p=d
  if 'start' in x:
   start=x['start'];end=x['end'];moves=x['moves']
   assert bag(start)==bag(terms(x.get('from','drop/sym/17_r96.in')))
   assert bag(end)==bag(terms(x.get('to','descent/w17_r93.in')))
  else:start=state(x['source']);end=state(x.get('target','standard'));moves=x['steps']
  verify(d,expand(start,[m*n,n*p,m*p]),2)
  s=bag(start);peak=len(start);cnt=Counter()
  for a,b in moves:
   for t in a:
    assert s[tuple(t)]>0;s[tuple(t)]-=1
   assert all(all(t) for t in b)
   if not b:assert len(a)==2 and a[0]==a[1] and 'target' not in x and 'start' not in x
   elif len(a)==1:assert merge(*b,*a)
   elif len(b)==1:assert merge(*a,*b)
   else:assert flip(*a,*b)
   s.update(map(tuple,b));peak=max(peak,s.total());cnt[len(a),len(b)]+=1
   if f=='descent/path.json' and len(b)==1:
    assert +s==bag(terms('descent/w17_r%d.in'%s.total()));print('merge after',cnt[2,2])
  assert +s==bag(end) and peak==x['peak'],f
  print(f,peak,len(moves),cnt)
for f in glob.glob('descent/*_Z.json')+glob.glob('drop/chains/*step*.json')+glob.glob('drop/*/*_Z.json'):
 x=load(f);z=x['terms'];verify([5]*3,z);assert len(z)==x['rank']
 assert bits(z)==(x['terms_bitmasks'] if 'terms_bitmasks' in x else terms(('drop/' if f.startswith('drop/') else '')+x['source']))
for f in glob.glob('descent/*_J.json'):
 x=load(f);z=expand(x['terms_bitmasks'],[25]*3);it=iter(x['mod4_correction'])
 verify([5]*3,[[[a+2*next(it) for a in v] for v in t] for t in z],4)
for f in glob.glob('descent/*ghost.json'):
 x=load(f)
 for key in ('before','integer','sign'):verify([5]*3,[t for t in x[key] if all(map(any,t))],4 if key=='sign' else 0)
 assert bits(x['before'])==bits(x['integer'])==bits(x['sign'])
 assert x['sign']==[[[(a+2)%4-2 for a in v] for v in t] for t in x['integer']]
 print(f,x['errors_sign'],[i for i,t in enumerate(x['integer']) if not all(map(any,t))])
x=load('inputs/strassen2_ghost_resurrection.json')
verify([4]*3,x['resurrected_integer_terms']);verify([4]*3,x['ghost_mod4_pm1'],4)
print('49 parity matches',bag(bits(x['resurrected_integer_terms']))==bag(terms('bridges/49.in')))
for r in (47,49):
 t=terms('bridges/%d.in'%r);assert t==[list(map(int,l.split())) for l in open('four/seed%d.txt'%r)]
 assert all(len(set(v))==r for v in zip(*t))
x=load('inputs/flip_445_r63_integer_escape.json');t=terms('rect/445.in')
for i,j,k in x['ordered_leg2_flips_from_published_seed']:
 assert t[i][k]==t[j][k]
 t[i]=xor(t[i],t[j],(k+1)%3);t[j]=xor(t[j],t[i],(k+2)%3)
print('445 four flips match',t==terms('rect/445z.in'))
for f in sorted(glob.glob('rect/runs/r[12]*.in.json')):
 x=load(f);assert terms(f[:-5])==x['terms_bitmasks'];print(f,x['rank'],x['full_jacobian_rank'],x['witness_weight'],x['carry_sum'])
for f in glob.glob('proofs/*.json'):
 x=load(f);assert x['rank']==len(x['terms_bitmasks'])
 if '555' not in f and '445' not in f:
  assert Path(f).with_suffix('.log').read_text().splitlines()[-1]=='done %s %s'%(x['input'],len(x['cells']))
for f in sorted(glob.glob('rect/*.blocks.json')):
 print(f,[(len(b['rows']),len(b['integer_blocks'])) for b in load(f)['blocks']])
for f in sorted(glob.glob('four/*.jsonl')):
 c=Counter()
 with open(f) as file:
  for line in file:
   try:x=json.loads(line)
   except json.JSONDecodeError:
    assert not file.read() and Path(f).stem in ('early','nested','groups');c['truncated']+=1;break
   c['object' if isinstance(x,dict) else x[0] if isinstance(x[0],str) else 'array']+=1
 print(f,c)
with open('audit/manifest.sha256','w') as out:
 for folder in 'drop rect four proofs slabs guided inputs descent bridges literature'.split():
  for f in sorted(Path(folder).rglob('*')):
   if not f.is_file() or not f.suffix:continue
   data=f.read_bytes()
   if f.suffix in ('.log','.lifts'):
    assert data.strip(),f
    if any(s in data.lower() for s in (b'aborted',b'failed',b'terminated')):print('incomplete',f)
   if f.suffix=='.json':json.loads(data)
   print(hashlib.sha256(data).hexdigest(),str(f),sep='  ',file=out)
print('PASS')
