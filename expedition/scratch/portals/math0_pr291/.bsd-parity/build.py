import os,sys,time,concurrent.futures as cf,subprocess as sp,pathlib,re,heapq,collections
from pathlib import Path
B,R,S=map(lambda k:Path(os.environ[k]),'BRS')
lean=os.environ['L']
changed=set(sp.check_output(['git','-C',R,'diff','--name-only','7dea51c0','HEAD','--','OAI'],text=True).splitlines())
imp=re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(OAI\.[\w.]+)',re.M)
deps={}; available=set(); cached=set(); priority={}
def path(m,ext):return Path(m.replace('.','/')+'.'+ext)
def visit(m,pr):
 if m in deps:return
 fn=path(m,'lean')
 parents=set(imp.findall((R/fn).read_text()))
 deps[m]=parents;priority[m]=pr
 for a in parents:visit(a,pr)
 o=path(m,'olean')
 if (B/o).exists() and str(fn) not in changed and parents<=cached:
  cached.add(m)
  o.parent.mkdir(parents=True,exist_ok=True)
  for ext in ['olean','olean.private','olean.server','ir','ir.sig']:
   p=path(m,ext)
   if (B/p).is_file() and not p.exists():p.symlink_to(B/p)
 if o.exists() and parents<=available:available.add(m)
for i,ms in enumerate([['RankCircuits.XL.Classic.Cadence','RankCircuits.XL.Modularity','Transcendence.Modularity.GalEC.Model','BSD.AtlasEuler','RankCircuits.Analytic.HW.Model'],['BSD.RADCOM.C09.Energy.Analytic'],['RankCircuits.LT.Coda'],['BSD.WeakBSD']]):
 for m in ms:visit('OAI.NumberTheory.'+m,i)
 print(i,len(deps),len(cached),len(available),flush=True)
if '--counts' in sys.argv:sys.exit()
children=collections.defaultdict(set)
pending={}
for m,ds in deps.items():
 if m in available:continue
 pending[m]=ds-available
 for d in pending[m]:children[d].add(m)
depth={}
def dist(m):
 if m not in depth:depth[m]=1+max([dist(c) for c in children[m]] or [0])
 return depth[m]
def key(m):return (priority[m],-dist(m),m)
q=[key(m) for m,p in pending.items() if not p];heapq.heapify(q)
Path('log').mkdir(exist_ok=True)
def build(m):
 out=path(m,'olean'); assert not out.is_symlink()
 out.parent.mkdir(parents=True,exist_ok=True)
 args=[lean,'-j2','-R',str(R),'-DautoImplicit=false']
 if '.BSD.RADCOM.' in m:args.extend(['-Dbackward.isDefEq.respectTransparency=false','-Dbackward.inferInstanceAs.wrap.reuseSubInstances=false'])
 with open('log/'+m+'.log','w') as f:
  return sp.call(args+['-o',out,R/path(m,'lean')],stdout=f,stderr=sp.STDOUT)
futs={}; nfailed=0
jobs=int(sys.argv[1])
t0=time.time()
with cf.ThreadPoolExecutor(jobs) as pool:
 while q or futs:
  while q and len(futs)<jobs:
   _,_,m=heapq.heappop(q)
   futs[pool.submit(build,m)]=m
  for f in cf.wait(futs,return_when=cf.FIRST_COMPLETED).done:
   m=futs.pop(f)
   rc=f.result()
   if rc==0:
    available.add(m)
    for c in children[m]:
     pending[c].remove(m)
     if not pending[c]:heapq.heappush(q,key(c))
   else:nfailed+=1
   print('%.1f'%(time.time()-t0),len(available), 'OK' if rc==0 else 'ERROR '+str(rc),m,flush=True)
print(len(deps)-len(available),'remaining',nfailed,'failed')
sys.exit(len(available)!=len(deps))
