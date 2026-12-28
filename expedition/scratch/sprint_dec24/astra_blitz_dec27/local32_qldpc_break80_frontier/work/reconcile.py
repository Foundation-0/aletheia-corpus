from pathlib import Path
import csv,json,sys
codes=json.loads(Path('deliverable/data/points.json').read_bytes())
def merge(mode):
 data={}
 for batch in ('firstpy','nextpy','lastpy'):
  q=Path('work/'+batch+mode+'.csv')
  if q.read_bytes()!=Path('work/'+batch+'.csv').read_bytes():raise ValueError(q)
  lines=q.read_text().splitlines();header=lines[0]
  for row in lines[1:]:
   n,k,w,p,d=row.split(',')[:5];name='-'.join([n,k,d])
   if name in data:raise ValueError(name)
   data[name]=row
 if sorted(codes)!=sorted(data):raise ValueError('incomplete')
 return header+'\n'+''.join(data[n]+'\n' for n in sorted(data))
raw=merge('')
if len(sys.argv)>1:
 for v in ('-O','-W error'):
  if merge(v)!=raw: raise ValueError(v)
Path('deliverable/results/python.csv').write_text(raw)
