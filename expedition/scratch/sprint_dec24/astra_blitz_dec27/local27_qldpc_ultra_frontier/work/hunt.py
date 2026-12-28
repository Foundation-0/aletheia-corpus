import time,subprocess,json,sys,runpy
from pathlib import Path
base=Path(__file__).parent
ls=runpy.run_path(str(base/'lifts.py'))
templates=json.loads((base/'parents.json').read_text())
def data(t,p):
 key=next(k for k in templates if k.startswith(str(t)+'-'))
 C=t//templates[key]['period']
 f,_,dim=ls['expressions'](templates[key],C)
 edges=[[i,j,*v] for i,r in enumerate(f['X']+f['Z']) for j,v in r]
 return key,C,f,dim,edges
def run(t,p,d,n,seed=8123,bin='sample',unit=0):
 key,C,f,dim,edges=data(t,p)
 h=[C,len(f['X']),len(f['Z']),len(edges),dim,p,d,n,seed,unit]
 inp=''.join(' '.join(map(str,r))+'\n' for r in [h,*edges])
 start=time.time()
 print('begin',t,p,d,n,seed,bin,flush=True)
 proc=subprocess.run([str(base.resolve()/bin)],input=inp,text=True,stdout=subprocess.PIPE)
 print('result',t,p,d,n,seed,bin,round(time.time()-start,3),proc.returncode,proc.stdout.strip(),flush=True)
if __name__=='__main__':
 for item in sys.argv[1:]:
  l=item.split(',');run(*map(int,l[:5]),*l[5:])
