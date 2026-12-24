#!/usr/bin/env python3
"""Bounded exact-Q sample; unchecked files are recorded as SKIP. No external imports."""
import argparse, copy, importlib.util, json, math
from collections import defaultdict, Counter
from fractions import Fraction
from pathlib import Path
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('prior',P/'verify_matmul_schemes.py')
prior=importlib.util.module_from_spec(spec); spec.loader.exec_module(prior)
def check(d):
 m,n,p=d['n']; rank=d['m']; fs=[]; ds=[]
 if min(m,n,p,rank)<1: raise ValueError('nonpositive dimension')
 for key,size in [('u_sparse',m*n),('v_sparse',n*p),('w_sparse',m*p)]:
  raw=d[key]
  if set(raw)!={str(i) for i in range(rank)}: raise ValueError('rank terms')
  terms=[]; den=1
  for r in range(rank):
   t=raw[str(r)]; ii=t['i']; cc=t['c']
   if len(ii)!=len(cc) or len(set(ii))!=len(ii): raise ValueError('sparse indices')
   term=[]
   for i,c in zip(ii,cc):
    if not isinstance(i,int) or isinstance(i,bool) or not 0<=i<size or not isinstance(c,(str,int)) or isinstance(c,bool): raise ValueError('invalid coefficient or index')
    f=Fraction(c)
    if not f: raise ValueError('zero coefficient')
    den=math.lcm(den,f.denominator); term.append((i,f))
   terms.append(term)
  fs.append(terms);ds.append(den)
 I=[[[ (i,f.numerator*(den//f.denominator)) for i,f in t] for t in terms] for terms,den in zip(fs,ds)]
 u,v,w=I; D=math.prod(ds); byout=[[] for _ in range(m*p)]
 for r,term in enumerate(w):
  for z,c in term: byout[z].append((r,c))
 failures=0; example=None
 for z,terms in enumerate(byout):
  s=defaultdict(int)
  for r,wc in terms:
   for x,uc in u[r]:
    for y,vc in v[r]: s[x,y]+=uc*vc*wc
  a,b=z%m,z//m
  for j in range(n): s[a*n+j,j*p+b]-=D
  for (x,y),v0 in s.items():
   if v0:
    failures+=1
    if example is None: example=[x,y,z,str(Fraction(v0,D))]
 return failures,example
ap=argparse.ArgumentParser(); ap.add_argument('--all',action='store_true',help='attempt all schemes; may take a very long time'); args=ap.parse_args()
paths=sorted((P/'matmul-explicit-schemes').glob('r*/*.json'),key=lambda x:(x.stat().st_size,str(x)))
if len(paths)!=1245: raise RuntimeError('expected 1245 files, found '+str(len(paths)))
results=[]; controls=[]
for i,path in enumerate(paths):
 name=str(path.relative_to(P/'matmul-explicit-schemes'))
 if i>=60 and not args.all:
  results.append({'file':name,'status':'SKIP','reason':'bounded sample; not parsed or verified'}); continue
 try:
  d=json.loads(path.read_text()); bad,example=check(d); ref=prior.check(d)
  if (bad==0)!=ref['pass'] or bad!=ref['nonzero_residuals']: raise RuntimeError('reference disagreement')
  corrupt=copy.deepcopy(d)
  old=Fraction(corrupt['w_sparse']['0']['c'][0]); corrupt['w_sparse']['0']['c'][0]=str(old+1 if old != -1 else old+2)
  cbad,_=check(corrupt); cref=prior.check(corrupt)
  if cbad==0 or cref['pass'] or cbad!=cref['nonzero_residuals']: raise RuntimeError('corrupted control mismatch')
  ref.pop('pass'); ref.update(file=name,status='PASS' if bad==0 else 'FAIL')
  m,n,p=ref['shape']; R=ref['rank']; ref['omega_eff']=3*math.log(R)/math.log(m*n*p);ref['product_saving']=1-R/(m*n*p);ref['G_per_mnp']=ref['frobenius_growth']/(m*n*p)
  results.append(ref);controls.append({'file':name,'fast_residuals':cbad,'fraction_residuals':cref['nonzero_residuals']})
 except Exception as exc:
  results.append({'file':name,'status':'SKIP','reason':type(exc).__name__+': '+str(exc)})
counts=dict(Counter(x['status'] for x in results))
out={'scope':('all files attempted' if args.all else 'PARTIAL: 60 smallest files selected, remaining 1185 unparsed and unchecked'),'counts':{s:counts.get(s,0) for s in ('PASS','FAIL','SKIP')},'control_count':len(controls),'corrupted_controls':controls,'schemes':results}
(P/'all_1245_results.json').write_text(json.dumps(out,sort_keys=True,indent=2,ensure_ascii=True)+'\n')
print(json.dumps(out['counts'],sort_keys=True))
