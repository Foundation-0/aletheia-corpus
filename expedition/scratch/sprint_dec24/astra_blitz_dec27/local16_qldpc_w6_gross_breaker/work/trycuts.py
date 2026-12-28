from pathlib import Path
import sys,json,time,subprocess
sys.path.insert(0,'deliverable/src')
from construct import certify
for tag in ['272-72-12','304-80-12','312-82-12','336-88-14','344-90-14']:
 f=Path('deliverable/data/codes/'+tag+'.json')
 obj=json.loads(f.read_bytes())
 for end in [1]:
  h={t:[[q-2 for q in r if q>=2] for r in obj['checks'][t] if i not in r] for i,t in enumerate('XZ')}
  spec={'period':1,'base':{t:[[[q,0]for q in r]for r in m] for t,m in h.items()}}
  t=time.monotonic()
  name,body,log=certify(spec,'work/cpp')
  print(tag,name,time.monotonic()-t,flush=True)
  Path('work/cert/'+name+'-8.json').write_text(body)
  Path('work/cert/'+name+'-8.out').write_text(log)
  Path('work/cand/'+name+'-8.json').write_text(json.dumps(dict(parent=tag,remove_X=[0],remove_Z=[1],period=1)))
