import json,sys
from pathlib import Path
sys.path.insert(0,'deliverable/src')
from construct import certify
root=Path('deliverable/data')
f=root/'patterns.json'
seeds=json.loads(f.read_bytes())
out={}
for tag in ['272-72-12','304-80-12','312-82-12','336-88-14','344-90-14']:
 spec=seeds[tag]
 p=spec['period']
 n=8*p
 if p>=42:
  perm=[7,2,1,4,3,6,5,0]
  shifts=dict(spec['base']['Z'][2])
  move=[p*perm[j]+(shifts[perm[j]]-t)%p for j in range(8) for t in range(p)]
  keep=[q for q in range(n) if q not in [0,move[0]]]
  item=dict(parent=tag,remove_X=[0],remove_Z=[move[0]],period=1,exchange=[keep.index(move[q]) for q in keep])
 else:
  item=dict(parent=tag,remove_X=[0],remove_Z=[1],period=1)
 name,body,log=certify(item,'work/cpp')
 print(tag,name,flush=True)
 out[name]=item
 Path('work/'+name+'.json').write_text(body)
 Path('work/'+name+'.out').write_text(log)
Path('work/cuts.json').write_text(json.dumps(out))
