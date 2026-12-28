import json
from pathlib import Path
rows=json.load(open('deliverable/baselines.json'))['rows']
start="""# Dense graphs of girth five on 186 to 220 vertices

At 200 vertices, a graph with **1,226 edges** improves the previous lower bound of 1,208. This study gives graph theorists the edge lists and proofs for 35 graphs whose shortest cycle has length five.

For every order from 186 through 210, the graph has more edges than the largest explicit count found in the [sources checked](sources.json) on 27 December 2026. The remaining ten graphs improve on a deletion construction. The maximum possible edge counts remain open.

## Direct comparisons

The Turán number $\\mathrm{ex}(n,\\{C_3,C_4\\})$ is the largest number of edges in a simple graph on $n$ vertices with no triangle or four-cycle. Each linked graph proves a lower bound. The previous column takes the largest direct count across the papers, public graph files and catalogues in [the comparison data](baselines.json).

| Vertices | Previous | Source | Edges | Gain |
| ---: | ---: | :--- | ---: | ---: |
"""
for r in rows[:25]:
 n=r['n']
 source='Goedgebeur et al.' if n==186 else ('Pullagurla' if n<193 or n==210 else 'Bong')
 start+=f"| {n} | {r['direct_max']:,} | {source} | [{r['edges']:,}](graphs/{n}.edges) | +{r['gain_over_direct']} |\n"
start+="""
**At 210 vertices**, the direct comparison uses the 1,271 edges in Pullagurla’s archive. Adding a leaf to the 209-vertex graph reported by Bong already gives 1,299. The gain over that consequence is **31 edges**.

Bong’s table attributes some lower bounds to an unpublished manuscript. Goedgebeur and coauthors explain why they left those values out of their comparison. This study keeps the higher published numbers even where the corresponding edge lists could not be checked.

## Orders without a direct comparison

No explicit table entries surfaced for 211 through 220. The ceiling below applies only to graphs obtained by deleting vertices from a 13-regular graph of order 226 and girth five. Each witness exceeds that ceiling. These ten rows do not count toward the 25 direct improvements.

| Vertices | Deletion ceiling | Edges | Excess |
| ---: | ---: | ---: | ---: |
"""
for r in rows[25:]:
 n=r['n']
 start+=f"| {n} | {r['induced_cap_226']:,} | [{r['edges']:,}](graphs/{n}.edges) | +{r['edges']-r['induced_cap_226']} |\n"
start+="""
## Construction and evidence

The [construction note](WHY_PEEL.md) explains how to remove points and lines while keeping many incidences. At order 200 the surviving incidences supply 959 edges. The choice of edges inside the groups supplies another 267.

The [formal proof](lean/Girth.lean) checks each graph’s order, size, simplicity and exact girth. Three separate programs agree on all 44,042 edges and the counts of five-cycles. Each run rejected all 280 damaged files. The [verification guide](VERIFY.md) gives the commands and explains the tests.

The comparisons cover the public material listed here. An earlier example or another consequence of a general construction could still improve the previous column. The study makes no claim about cages or the separate problems that allow triangles or forbid five-cycles.
"""
Path('deliverable/README.md').write_text(start)
