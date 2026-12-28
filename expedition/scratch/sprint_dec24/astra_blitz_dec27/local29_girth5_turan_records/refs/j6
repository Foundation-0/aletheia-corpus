# New lower bounds for ex(n; {C3, C4, C5}) (girth ≥ 6), 186 ≤ n ≤ 194

**Problem.** ex(n; {C3,C4,C5}) is the largest number of edges in a graph on n vertices with girth at least 6. Exact values are known up to n = 64 (Afzaly–McKay, <https://users.cecs.anu.edu.au/~bdm/data/extremal.html>). For larger n only lower bounds from explicit graphs are known.

**Previous best known values.** K. Marshall, *Extremal networks and connectivity*, PhD thesis, University of Newcastle, 2011, Appendix B, Table B.2. Thesis: <https://openresearch.newcastle.edu.au/articles/thesis/Extremal_networks_and_connectivity/29001785>. For 183 ≤ n ≤ 192 that table grows by +2 per vertex from the incidence graph of PG(2,9) (182 vertices, 910 edges). From n = 193 it uses Brown's 10-regular girth-6 graph on 200 vertices (1000 edges) with vertices deleted. We found no later table; searches were done in December 2026.

| n | old | **new** |
|---|---|---|
| 186 | 917 | **918** |
| 187 | 919 | **921** |
| 188 | 921 | **925** |
| 189 | 923 | **929** |
| 190 | 925 | **932** |
| 191 | 927 | **936** |
| 192 | 929 | **940** |
| 193 | 937 | **945** |
| 194 | 946 | **950** |

**Why these are not simple constructions.** We checked the two constructions the table uses, and both fall short of the new values:
- **Adding vertices to PG(2,9).** Any two lines of PG(2,9) meet, so a new vertex can be joined to at most one existing line (or point). Pure additions therefore give only +1 per vertex.
- **Deleting vertices from Brown's 200-vertex graph.** Deleting k vertices leaves at most 1000 − 10k + ex(k; {C3,C4,C5}) edges. That is at most 946 for n = 194, 937 for n = 193, and below the new value for every smaller n listed.

The new graphs are bipartite, with parts of 93–96 vertices on each side. They come from local search, not from either construction. (As bipartite C4-free graphs they also give lower bounds for the Zarankiewicz numbers z(m,n;2,2) at these sizes. Published tables of those, such as Damásdi–Héger–Szőnyi 2013, stop at m ≤ 31.)

## Files
- `graphs_girth6.txt`: one graph per line, `n m graph6`.
- `verify.py`: standard library only. For each graph it checks the vertex and edge counts. It also checks that for every edge uv there is no other u–v path of length ≤ 4, so there is no cycle of length ≤ 5.

## How they were found
Computer search run by an AI coding agent (Claude). We started an up-run from the incidence graph of PG(2,9). At each step it adds a vertex joined to a maximum set of vertices pairwise at distance ≥ 4 (exact maximum clique). It then runs a local search that re-inserts random vertices the same way and greedily adds edges joining vertices at distance ≥ 5. Each graph was verified by a breadth-first-search girth computation (girth exactly 6) and independently by `verify.py`.
