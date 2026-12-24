import pathlib,sys,json,concurrent.futures as cf,re
from fetch import fetch,ROOT
jobs=[]
for p in (ROOT/'0thernes').glob('*/census.json'):
 d=json.loads(p.read_text())
 if not d['math_or_recent'] or not (p.parent/'tree.json').exists():continue
 t=json.loads((p.parent/'tree.json').read_text())
 paths={x['path']:x for x in t}
 for path in ['README.md','CLAIMS.md','LIMITATIONS.md']:
  if path in paths and paths[path].get('size',0)<250000:jobs.append(('0thernes/'+p.parent.name,path,None))
for path in ['registry/RESULTS_LEDGER.json','registry/PAPERS.json','registry/LAWS_AND_DISCOVERIES.json','registry/SOLVED_AND_ATLAS_BRIDGE.json']:
 jobs.append(('0thernes/0thernes-research-archive',path,None))
with cf.ThreadPoolExecutor(max_workers=6) as e:
 for f in cf.as_completed([e.submit(fetch,*x) for x in jobs]):
  try:f.result()
  except Exception as ex:print('FAIL',repr(ex),flush=True)
