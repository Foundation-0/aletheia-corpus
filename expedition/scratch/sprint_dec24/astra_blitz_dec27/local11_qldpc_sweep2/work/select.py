import json,os
from pathlib import Path
W=Path(os.environ['W'])
cuts=[['96-6-7',[42],[],7],['123-6-9',[],[121],9],['119-10-11',[],[27],11],['119-10-10',[102,13],[59,3],9]]+[[s,[0],[1],11] for s in '232-62-12 240-64-12 248-66-12 256-68-12 264-70-12 288-76-12 296-78-12'.split()]
for s,*_ in cuts:
 Path('data/parents',s+'.json').write_bytes((W/'h'/(s+'.json')).read_bytes())
qc={}
for line in open('results/coupled.txt'):
 if not line.startswith('hit '):continue
 h,*v=line.strip().split(' |')
 n,k,d,w=map(int,h.split()[1:])
 if n in qc:continue
 qc[n]=[n,k,d,w,[list(map(int,r.split()))for r in v]]
def dump(name,lst):
 Path('data',name+'.json').write_text('[\n'+',\n'.join('  '+json.dumps(x)for x in lst)+'\n]\n')
dump('cuts',cuts)
dump('qc',list(qc.values()))
