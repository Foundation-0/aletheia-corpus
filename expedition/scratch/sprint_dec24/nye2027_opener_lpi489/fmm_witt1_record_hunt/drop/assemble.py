"""Encode explicit F2 paths as multiset rewrites. Verification in pathcheck.cpp."""
import json
from pathlib import Path
from collections import Counter
def read(p):return json.loads(Path(p).read_text())
def load(p):return [tuple(map(int,row.split())) for row in Path(p).read_text().splitlines()[1:]]
def terms(u):return list(map(tuple,u))
def xor(x,y,t):
    z=list(x);z[t]^=y[t];return tuple(z)
def expand(p):
    c=Counter(load(p['source']))
    path=[]
    def append(a,b):
        assert not (Counter(a)-c)
        c.subtract(a);c.update(b)
        path.append((a,b))
    for a,b in p['steps']:
        a,b=terms(a),terms(b)
        if not b:
            # To remove a duplicated term D, choose another summand P.
            # First split P until one piece shares two legs with D.
            # Add D twice to that piece, then undo the auxiliary splits.
            x,y=a;assert x==y
            p=min((z for z in c if c[z] and z!=x),key=lambda z: sum(l!=r for l,r in zip(z,x)))
            diff=[i for i in range(3) if p[i]!=x[i]]
            splits=[]
            for i in diff[:-1]:
                q=tuple(x[j] if j==i else p[j] for j in range(3))
                splits.append(([p],[q,xor(p,x,i)]))
                append(*splits[-1]);p=q
            z=xor(p,x,diff[-1])
            append([p,x],[z]);append([z,x],[p])
            for a,b in reversed(splits):append(b,a)
        else: append(a,b)
    return path
def finish(k):
    out=[]
    a=read(f'chains/{k}_step0_r96.json')
    for h,e in enumerate(read(f'chains/{k}_chain.json')['steps']):
        b=read(f'chains/{k}_step{h+1}_r{95-h}.json')
        x=a['terms_bitmasks'][a['labels'].index(e['keep'])]
        y=a['terms_bitmasks'][a['labels'].index(e['erase'])]
        z=b['terms_bitmasks'][b['labels'].index(e['keep'])]
        out.append(([x,y],[z]))
        a=b
    return out
def stream(p):
    print(p['source'],p['target'],p['peak'],len(p['steps']))
    for a,b in p['steps']:
        print(len(a),len(b),*(z for t in a+b for z in t))
for i in range(9):
    p=read(f'compressed_paths/{i}.json')
    steps=expand(p)
    k=0
    if i>=6:
        k=[12,17,19][i-6]
        steps=[(b,a) for a,b in reversed(steps)]+finish(k)
    source='standard' if k else p['source']
    target=f'sym/{k}_r93.in' if k else 'standard'
    n=125 if k else len(load(source))
    peak=n
    for a,b in steps:
        n+=len(b)-len(a)
        peak=max(n,peak)
    assert n==(93 if k else 125)
    r=dict(source=source,target=target,field='F2',peak=peak,steps=steps)
    file=Path(f'paths/{i}.json')
    file.write_text(json.dumps(r,separators=(',',':'))+'\n')
    stream(read(file))
