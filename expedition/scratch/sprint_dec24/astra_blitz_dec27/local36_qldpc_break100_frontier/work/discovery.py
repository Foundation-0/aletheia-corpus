from pathlib import Path
import json,runpy
encode=runpy.run_path('src/replay.py')['encode']
points=json.loads(Path('data/points.json').read_bytes())
rows=[Path('results/cpp.csv').read_text().splitlines()[0]]
for key,info in sorted(points.items()):
 f=Path('../work',key+'.sol')
 a=json.loads(Path('data/codes',key+'.json').read_bytes())
 if encode(a,info['period'],info['w'],True)!=f.with_suffix('.in').read_text():raise ValueError(key)
 fields,x,z=[line.split() for line in f.read_text().splitlines()]
 for t,r in zip('XZ',(x,z)):
  if t!=r[0] or list(map(int,r[4:]))!=a['distance'][t]['witness']:raise ValueError(key)
 rows.append(','.join(fields+[x[1],z[1]]+x[2:4]+z[2:4]))
Path('results/discovery.csv').write_text('\n'.join(rows)+'\n')
