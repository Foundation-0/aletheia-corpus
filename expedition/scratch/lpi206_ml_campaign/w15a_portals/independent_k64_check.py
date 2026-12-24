from pathlib import Path
import re
source = (Path(__file__).parent / 'zenodo_25445161' / 'PerfectOneFactorization.lean').read_text()
match = re.search(r'let mates : List \(Fin 64\) :=\s*\[([^\]]+)\]', source)
if not match:
    raise SystemExit('FAIL starter not found')
starter = [int(n) for n in re.findall(r'\d+', match.group(1))]
if len(starter) != 64 or any(v == u or not 0 <= u < 64 or starter[u] != v for v,u in enumerate(starter)):
    raise SystemExit('FAIL starter involution')
def shift(i, v):
    return (v+i)%63 if v<63 else 63
factors = [[shift(i,starter[shift(-i,v)]) for v in range(64)] for i in range(63)]
edges = {}
for i, f in enumerate(factors):
    for v, u in enumerate(f):
        if v < u:
            if (v,u) in edges:
                raise SystemExit('FAIL edge repeated')
            edges[v,u] = i
if len(edges) != 2016:
    raise SystemExit('FAIL edge coverage')
count=0
for i in range(63):
    for j in range(i+1,63):
        v=0
        seen=set()
        for step in range(64):
            if v in seen:
                raise SystemExit(f'FAIL cycle {i},{j}')
            seen.add(v)
            v = factors[i if step%2==0 else j][v]
        if v != 0 or len(seen) != 64:
            raise SystemExit(f'FAIL closure {i},{j}')
        count+=1
if count != 1953:
    raise SystemExit('FAIL count')
print('PASS 63 perfect matchings, 2016 distinct edges, 1953 Hamilton cycles')
