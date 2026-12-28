from fractions import Fraction
import csv,json,collections,sys,statistics
from pathlib import Path
p=Path(sys.argv[1])
def rows(file):return list(csv.DictReader((p/(file+'.csv')).open()))
s=json.load((p/'summary.json').open())
for m in ['full','attention','mlp','soft','rtn3','rtn4','braid3','braid4','rtn_guard3','rtn_guard4','gate_shared3','gate_shared4']:
 r=s['correct_by_task'][m];print(m,r['2048'],[sum(q) for i,q in sorted(r.items(),key=lambda kv:int(kv[0]))])
for b in [0,3,4]:
 a=[x for x in s['images'] if x['bits']==b]
 print('bits',b,'gap',min(Fraction(x['gap']) for x in a),'eps',max(Fraction(x['epsilon']) for x in a),'min,max bpw',min(x['bpw'] for x in a),max(x['bpw'] for x in a))
 for t in s['order']:
  use=[x for x in a if x['task']==t]
  print(t, 'min gap',min(float(Fraction(x['gap'])) for x in use), 'max eps',max(float(Fraction(x['epsilon'])) for x in use))
for n in [1024,4096,8192]:
 for t in ['stream','batch','forward']:
  a=[x for x in rows('throughput') if int(x['length'])==n and x['mode']==t]
  sp=[int(x['tokens_per_s'])/1.e6 for x in a]
  print(n,t,'med %.3f'%statistics.median(sp),'peak',max(float(x['peak_array_bytes']) for x in a)/1.e6,sp)
for b in [3,4]:
 failed=[x for x in rows('failures') if int(x['bits'])==b]
 print('survivors',b,[(x['task'],x['seed']) for x in failed if x['correct_2048_of_200']=='200'])
 print('misses',sum(int(x['lost_tie'])for x in failed),sum(int(x['outscored'])for x in failed))
for m in ['mlp','attention','soft','full']:
 print(m,'train',sum(int(x['train_correct']) for x in rows('training') if x['method']==m))
