import json,subprocess,sys
from pathlib import Path
def load(i):return json.loads(Path(f'paths/{i}.json').read_text())
def encode(a,b):return ' '.join(map(str,[len(a),len(b)]+[z for t in a+b for z in t]))
def emit(p):
    print(p['source'],p['target'],p['peak'],len(p['steps']))
    for a,b in p['steps']:print(encode(a,b))
for i in range(9):
    p=load(i);f=Path(f'scheduled/{i}.txt')
    f.write_text(str(len(p['steps']))+'\n'+'\n'.join(encode(*s) for s in p['steps'])+'\n')
for i in range(6):
  for j in range(6,9):
    f=Path(f'scheduled/{i}_{j}.order')
    p=load(i);q=load(j)
    seed=489800+10*i+j
    subprocess.run(['./schedule',f'scheduled/{i}.txt',f'scheduled/{j}.txt',p['source'],str(seed),'200',str(f)],check=True,stdout=sys.stderr)
    hi,n,*order=map(int,f.read_text().split())
    assert sorted(order)==list(range(n))
    steps=p['steps']+q['steps']
    r=dict(source=p['source'],target=q['target'],field='F2',peak=hi,seed=seed,steps=[steps[h] for h in order])
    f=Path(f'scheduled/{i}_{j}.json')
    f.write_text(json.dumps(r,separators=(',',':'))+'\n')
    emit(json.loads(f.read_text()))
