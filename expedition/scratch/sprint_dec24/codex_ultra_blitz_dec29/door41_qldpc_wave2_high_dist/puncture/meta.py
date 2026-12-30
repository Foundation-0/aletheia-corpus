from replay import *
from search import exact_log, mask
import re
def derive(filename):
    path=here/filename
    slug=path.stem
    n,k,d=map(int,slug.split('-')[:3])
    target=json.loads(path.read_text())
    parent,ms=re.fullmatch(r'[0-9-]+w\d+-from-([a-z0-9-]+)-([XZ0-9-]+)',slug).groups()
    moves=[[i[0],int(i[1:])] for i in ms.split('-')]
    initial=outcome(parent,moves)
    add={c:target[c][len(initial[c]):] for c in 'XZ'}
    rec=dict(parent=parent,moves=moves,add=add,file=filename)
    if replay(rec)!=target:raise ValueError(path)
    a,b=([mask(v) for v in target[c]] for c in 'XZ')
    if n-len(a)-len(b)!=k or any((x&z).bit_count()&1 for x in a for z in b):raise ValueError(path)
    rec['counts']={}
    for c,x,z in [('X',a,b),('Z',b,a)]:
        logs=exact_log(x,z,n,d)
        if not logs or logs[0].bit_count()!=d:raise ValueError((path,c,logs))
        rec['counts'][c]=len(logs)
    return f'{n}-{k}-{d}',rec
chosen=['37-7-5-w6-from-38-8-5-X2','47-5-5-w5-from-48-6-5-X9','55-7-5-w5-from-56-8-5-X8','62-9-5-w5-from-64-10-5-X0-X0','55-9-6-w6-from-56-10-6-X38','79-15-6-w6-from-80-17-6-Z32','89-18-6-w6-from-90-20-6-b-X0','94-6-7-w5-from-96-6-7-X48-Z45']
chosen+=['53-7-7-w7-from-54-8-7-Z1','79-16-7-w7-from-80-20-7-X0']
data=dict(derive(p+'.json') for p in chosen)
data['111-6-8']=dict(parent='112-6-8',moves=[],collapse=[0,56],add=dict(X=[],Z=[]),file='111-6-8-w5-from-112-6-8-Xcollapse0-56.json',counts=dict(X=68,Z=54))
(here/'provenance.json').write_text(json.dumps(data,indent=2)+'\n')
