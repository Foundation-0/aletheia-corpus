"""Measure CNOT-bearing ticks in the flattened published memories."""
import stim,json,sys,csv
from pathlib import Path
root=Path('official')
def cx(p):
 c=stim.Circuit.from_file(p).flattened()
 t=0;times=set();pairs=0
 for g in c:
  if g.name=='TICK':t+=1
  elif g.name=='CX':
   times.add(t)
   pairs+=len(g.targets_copy())//2
 return len(times),pairs,c.num_qubits
table=[]
for s in sys.argv[1:]:
 a=json.loads((root/'codes'/(s+'.json')).read_text())
 entry=[s,a['n'],a['k'],a['distance']['d'],max(map(len,a['checks']['X']+a['checks']['Z']))]
 if a.get('circuit'):
  for v in 'xz':
   r=a['circuit']['rounds'];f=root/'circuits'/s/f'memory_{v}.stim'
   if f.is_file():
    n,p,q=cx(f);table.append(entry+[v,r,a['circuit']['d_circ'][v.upper()]['value'],n,n/r,p,q])
 else:table.append(entry+['']*7)
with open('audit/benchmarks.csv','w') as f:
 w=csv.writer(f);w.writerow('slug n k d w side rounds d_circ CX_ticks slots_per_round total_CX physical'.split());w.writerows(table)
