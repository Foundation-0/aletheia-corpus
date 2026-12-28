from pathlib import Path
import json
src=json.loads(Path('data/sources.json').read_bytes())
c={n:(x,y) for n,x,y in src["table"]}
d={int(s[0]):int(s[5]) for s in map(str.split,Path('../work/comp.log').read_text().splitlines()[:8])}
rows=[tuple(map(int,s.split())) for s in Path('data/claims.txt').read_text().splitlines()]
s="""# Lower bounds for graphs with no triangles or four-cycles

The eight graphs below improve the strongest published counts located by 3 to 7 edges. At 140 vertices the new count is **742**. The two published tables give 734 and 735. Keeping any 140 vertices of the published 145-vertex graph gives at most 740 edges.

## Main results

The first two source columns give the lower bounds from Bong and Goedgebeur et al. The published column takes the largest count found at that order, including Pullagurla's 712 at 137 vertices. Gain is measured against that column. The deletion column gives the exact maximum within the single 145-vertex graph.

| Vertices | Bong | Goedgebeur et al. | Published | Deletion | New | Gain |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
"""
for n,p,m in rows[:8]:
 x,y=c[n]
 s+=f"| {n} | {x} | {y} | {p} | {d[n]} | **{m}** | +{m-p} |\n"
s+="""
The [source review](REPORT.md) covers the entries located through 27 December 2026. The graph proofs establish lower bounds. They leave open whether a larger graph on the same number of vertices exists, or whether another source already gives the same count.

## Further table updates

The 23 counts below also exceed the published numbers located at their respective orders. Each count can be reproduced from an existing graph by the operation shown. These rows are listed separately because that derivation gives the same bound without the field construction.

| Vertices | Bong | Goedgebeur et al. | Published | Certified | Gain | Other construction |
| ---: | ---: | ---: | ---: | ---: | ---: | :--- |
"""
for n,p,m in rows[8:]:
 x,y=c[n]
 op='Extend 145' if n<=150 else 'Delete from 163' if n<=160 else 'Extend 163'
 s+=f"| {n} | {x} | {y} | {p} | {m} | +{m-p} | {op} |\n"
s+="""
The comparison counts refer to edges. Equal counts do not establish that the graphs are isomorphic. The [edge lists](data/edges.txt) give one certified example per order.
"""
Path('FINDINGS.md').write_text(s)
