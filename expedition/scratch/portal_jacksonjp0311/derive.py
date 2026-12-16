import csv,os,json,math,statistics
from collections import defaultdict, Counter
from pathlib import Path
C=Path(os.environ['C']);data=C/'cortex-artificial-cognition/data'
def read(fn):return json.loads(fn.read_text())
r=read(next(data.glob('v52_trackC*')))
print(r.keys())
for k,item in r.items():
 if isinstance(item,dict) and 'layer_mri' in item:
  a=item['layer_mri'];print(k,len(a),[e['layer'] for e in a],sum(e['effective_shannon_rank'] for e in a)/len(a))
joint=read(next(data.glob('v51_trackC*')))
p=joint['paired_joint_vs_base']
m=p['fixes']+p['breaks']
print('two-sided sign',min(1,2*sum(math.comb(m,i) for i in range(min(p['fixes'],p['breaks'])+1))/2**m))
folder=next((C/'pr').glob('angular*'))/'data'
with (folder/'path_vs_net.csv').open() as f:
 x=list(csv.DictReader(f))
print('angular path rows',len(x),'max net-path',max(float(v['net_angle_deg'])-float(v['path_len_blocks_deg']) for v in x),'max path-substeps',max(float(v['path_len_blocks_deg'])-float(v['path_len_substeps_deg']) for v in x))
a=defaultdict(list)
with (folder/'edit_comparison.csv').open() as f:
 for v in csv.DictReader(f):a[v['rel_norm'],v['arm']].append((float(v['sigma_change_rel']),float(v['kl_mean_nats'])))
for k,v in sorted(a.items()):print(k,len(v),*(round(statistics.mean(z),10) for z in zip(*v)))
for k in ['Cortex/cortex/ranker/model.py','agent-colony/colony/athanor_coherence.py']:
 alt=k.replace('Cortex/','HELIX/CORTEX_ROOT/').replace('agent-colony','one-mind')
 print(k,alt,'same bytes',(C/k).read_bytes()==(C/alt).read_bytes())
for n in (44,45,46,47,48):
 for f in sorted(data.glob(f'v{n}*.json')):
  if 'preregister' in f.name:continue
  j=read(f)
  print(f.name,j.get('verdict'),[k for k in j if 'sha' in k])
with (folder/'edit_comparison.csv').open() as f:
 rows=list(csv.DictReader(f))
 for cond in [True,False]:
  group=[z for z in rows if (z['arm']=='rotation_cayley' and float(z['rel_norm'])==0.4)==cond]
  actual=[float(v['achieved_rel_norm']) for v in group]
  print('high rotation' if cond else 'other arms or smaller',len(group),min(actual),max(actual),max(abs(float(v['achieved_rel_norm'])-float(v['rel_norm'])) for v in group))
