import concurrent.futures as cf
import json,runpy,types
from pathlib import Path
work=Path('.work/bench')
def worker(task):
    key,r,u,replay=task
    ns=runpy.run_path('bench/run.py')
    fn=ns['sample']
    fn.__globals__.update(exe=str(ns['WORK']/('traced' if replay else 'memory')),source=ns['digest']((ns['ROOT']/'bench/memory.cpp').read_bytes()),config=types.SimpleNamespace(replay=replay))
    name=f'{key}_{r}_{u}.json'
    if (work/name).is_file() or (not replay and (ns['OUT']/name).is_file()):
        return
    result=fn((key,r,u))
    if replay:
        (work/name).write_text(json.dumps(result))
key='180-12-12-b'
with cf.ThreadPoolExecutor(max_workers=4) as pool:
    for phase in (False,True):
        periods=(1,3,12) if not phase else (12,3,1)
        list(pool.map(worker,[(key,r,u,phase) for r in periods for u in (5,3,2,1)]))
