"""Second count of matrix orbits on each finite graph via stabilisers."""
from pathlib import Path
import runpy
from itertools import combinations
from collections import Counter
import json

root=Path(__file__).resolve().parent/'replay'
f=runpy.run_path(str(root/'classify.py'))
def automorphisms(n,edges):
    neighbours=[set() for _ in range(n)]
    for i,j in edges:
        neighbours[i].add(j)
        neighbours[j].add(i)
    colours=list(map(len,neighbours))
    for _ in range(n):
        code=[(colours[i],tuple(sorted(colours[j] for j in nbr))) for i,nbr in enumerate(neighbours)]
        colours=[code.index(c) for c in code]
    maps={}
    def visit():
        if len(maps)==n:
            yield [maps[i] for i in range(n)]
            return
        i=min((j for j in range(n) if j not in maps),
              key=lambda j:(colours.count(colours[j]),-len(neighbours[j]&maps.keys())))
        for j in range(n):
            if j in maps.values() or colours[j]!=colours[i]:continue
            if any((u in neighbours[i])!=(v in neighbours[j]) for u,v in maps.items()):continue
            maps[i]=j
            yield from visit()
            del maps[i]
    yield from visit()

raw=set()
matrix=f['matrix']
def observe(p,den,edges):
    m=matrix(p,den,edges)
    if m is not None:
        raw.add(tuple(tuple(r) for r in m))
    return m
f['solve'].__globals__['matrix']=observe
cert=json.loads((root/'CERT.json').read_bytes())['plane']
result={}
for idx,word in enumerate((root/'graph6.txt').read_text().split()):
    if idx<2 or idx in cert['flexible']:continue
    n,E=f['graph6'](word)
    raw.clear()
    f['solve'](n,E)
    group=list(automorphisms(n,E))
    covered=set()
    sizes=[]
    for m in raw:
        if m in covered:continue
        orbit={tuple(tuple(m[i][j] for j in g) for i in g) for g in group}
        if not orbit<=raw or orbit&covered:
            raise AssertionError(idx)
        sizes.append(len(orbit))
        covered.update(orbit)
    if len(sizes)!=len(cert['solutions'][str(idx)]) or covered!=raw:raise AssertionError(idx)
    result[idx]={'group':len(group),'matrices':len(raw),'orbits':sorted(sizes)}
print(json.dumps(result,sort_keys=True))
