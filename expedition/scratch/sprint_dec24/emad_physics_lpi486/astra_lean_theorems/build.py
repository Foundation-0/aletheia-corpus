from pathlib import Path
import graphlib,subprocess,os,re,concurrent.futures as cf,time
d=Path(os.environ['D'])
files={str(f)[:-5].replace('/','.'):f for f in Path('.').rglob("*.lean") if f.name not in ('lakefile.lean','Replay.lean','Checks.lean')}
deps={m:set(re.findall(r'^(?:public )?import (?:all )?(\S+)',f.read_text(),re.M)) & files.keys() for m,f in files.items()}
g=graphlib.TopologicalSorter(deps)
order=list(g.static_order())
dist={m:0 for m in files}
for m in reversed(order):
 for n in deps[m]:dist[n]=max(dist[n],dist[m]+1)
print(len(files),max(dist.values()))
g=graphlib.TopologicalSorter(deps);g.prepare()
def run(m):
 f=files[m]; o=d/f.with_suffix('.olean');o.parent.mkdir(exist_ok=True,parents=True)
 if m=="Physics.Cartan.Curvature":
  while not o.exists() and Path("/proc/2672865").exists():time.sleep(1)
  if o.exists():time.sleep(1)
 if o.exists():return
 t=time.time()
 with open(d/(m+'.log'),'w') as log:subprocess.run(['lean','-j4','-DwarningAsError=true','-o',str(o),str(f)],stdout=log,stderr=log,check=True)
 print(m,round(time.time()-t,1))
ready=[]; tasks={}
with cf.ThreadPoolExecutor(4) as pool:
 while g.is_active():
  ready.extend(g.get_ready());ready.sort(key=dist.get)
  while ready and len(tasks)<4:
   m=ready.pop();tasks[pool.submit(run,m)]=m
  for fut in cf.wait(tasks,return_when=cf.FIRST_COMPLETED).done:
   fut.result();g.done(tasks.pop(fut))
