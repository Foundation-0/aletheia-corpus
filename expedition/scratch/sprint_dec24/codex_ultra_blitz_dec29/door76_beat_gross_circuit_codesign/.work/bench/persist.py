import concurrent.futures as cf
import json,runpy,types
from pathlib import Path
work=Path('.work/bench')
done={(s,int(r),int(u)) for s,r,u,*_ in [row.split() for row in (work/'replay.txt').read_text().splitlines()]}
def worker(task):
    key,r,u=task
    ns=runpy.run_path('bench/run.py')
    fn=ns['sample']
    fn.__globals__.update(exe=str(ns['WORK']/'traced'),source=ns['digest']((ns['ROOT']/'bench/memory.cpp').read_bytes()),config=types.SimpleNamespace(replay=True))
    name=f'{key}_{r}_{u}.json'
    if (work/name).is_file(): return
    result=fn(task)
    (work/(name+'.tmp')).write_text(json.dumps(result))
    (work/(name+'.tmp')).replace(work/name)
tasks=[]
for path in Path('results/bench').glob('*.json'):
 code,r,u=path.stem.split('_')
 if code!='180-12-12-b':
  tasks.append((code,int(r),int(u)))
tasks.sort(key=lambda t:(t in done,t[0] not in {'144-12-12','144-12-12-r','180-12-12'} if t in done else False,-t[1]*(4+t[2])))
with cf.ThreadPoolExecutor(max_workers=7) as pool:
    list(pool.map(worker,tasks))
