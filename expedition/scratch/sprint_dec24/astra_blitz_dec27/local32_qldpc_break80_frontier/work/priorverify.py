import csv,glob,json
from pathlib import Path
pool=[]
for i in (3,11,16,27):
 files=sorted(glob.glob(f'../local{i}_*qldpc*/deliverable/data/codes/*.json'))
 for f in files:
  a=json.loads(Path(f).read_text())
  t=(a['n'],a['k'],a.get('d',a.get('distance',{}).get('d')),max(len(r)for rs in a['checks'].values() for r in rs))
  if t[2]!=int(Path(f).stem.split('-')[2]):raise ValueError(f)
  pool.append(t)
 print(i,len(files))
print('others',set(tuple(map(int,row)) for row in list(csv.reader(Path('deliverable/data/prior.csv').read_text().splitlines()))[1:])-set(pool))
print('missing',set(pool)-set(tuple(map(int,row)) for row in list(csv.reader(Path('deliverable/data/prior.csv').read_text().splitlines()))[1:]))
