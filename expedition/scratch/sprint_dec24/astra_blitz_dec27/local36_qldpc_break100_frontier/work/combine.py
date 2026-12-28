from pathlib import Path
import json,hashlib
def sha(a):return hashlib.sha256(a).hexdigest()
points=json.loads(Path('data/points.json').read_bytes())
rows=['mode,records,transcript_sha256,corruptions,rejections_sha256']
for i,mode in enumerate(('-I -B','-I -O -B','-I -B -W error')):
 data=[]
 for key in sorted(points):
  header,line=Path('../work',key+'.py'+str(i)).read_text().splitlines()
  if not data:data.append(header)
  if header!=data[0] or '-'.join(line.split(',')[j]for j in (0,1,4))!=key:raise ValueError(key)
  data.append(line)
 body=('\n'.join(data)+'\n').encode()
 bad=Path('../work/neg'+str(i)).read_bytes()
 if not i:Path('results/python.csv').write_bytes(body)
 if body!=Path('results/python.csv').read_bytes() or bad!=Path('results/negative.csv').read_bytes():raise ValueError(mode)
 rows.append(','.join([mode,str(len(points)),sha(body),str(len(bad.splitlines())-1),sha(bad)]))
Path('results/modes.csv').write_text('\n'.join(rows)+'\n')
