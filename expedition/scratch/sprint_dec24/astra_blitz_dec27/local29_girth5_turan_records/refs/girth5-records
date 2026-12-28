# New lower bound: ex(198; {C3, C4}) ≥ 1167

**Problem.** ex(n; {C3, C4}) is the largest number of edges in a graph on n vertices with girth at least 5 (no triangles and no 4-cycles). It is OEIS [A006856](https://oeis.org/A006856) and the subject of [Erdős Problem #573](https://www.erdosproblems.com/573). Exact values are known only up to n = 53. Beyond that, only lower bounds from explicit graphs are known.

**Previous record.** J. Goedgebeur, J. Jooken, G. Joret and T. Van den Eede, *Improved lower bounds on the maximum size of graphs with girth 5*, [arXiv:2508.05562](https://arxiv.org/abs/2508.05562). Version 2 (22 Sep 2026), Table 1 and Table 8, gives:

| n | earlier literature | Goedgebeur et al. (best known) | **this graph** |
|---|---|---|---|
| 198 | 1163 | 1166 | **1167** |

To our knowledge (checked December 2026) 1166 was the best published lower bound for n = 198.

Their graphs are at [github.com/AGT-Kulak/searchMaxSizeMinGirth](https://github.com/AGT-Kulak/searchMaxSizeMinGirth) (`resultGraphs/`). Their best graph for n = 198 has 1166 edges.

## Files

- `graph_n198_e1167_edges.txt`: the edge list. There are 198 vertices numbered 0..197, one edge per line.
- `graph_n198_e1167.g6`: the same graph in graph6 format.
- `verify.py`: checker using the standard library only. It runs in about a second.
  - It confirms 198 vertices, 1167 distinct edges and that the .g6 file matches the edge list.
  - It confirms that no two adjacent vertices share a neighbour (so there are no triangles).
  - It confirms that no two vertices share two neighbours (so there are no 4-cycles).

```
python verify.py
OK: n=198, m=1167, no C3, no C4 (girth >= 5); degrees 7..14
```

## How it was found

This came from a computer search run by an AI coding agent (Claude). The construction is simple:

1. Take the best known graph for n = 197 from the repository above (1160 edges). In Goedgebeur et al. it was found only in their last "down" run. Their "up" run, which builds n = 198 from n = 197, therefore never started from it.
2. Add a new vertex and join it to a largest set of vertices that are pairwise at distance at least 3. Such a set can be joined to one new vertex without creating a triangle or a 4-cycle. An exact maximum-clique search in the "distance ≥ 3" graph found such a set of size 7: {0, 1, 18, 20, 55, 104, 124}.
3. The result has 1160 + 7 = 1167 edges and girth 5.

The graph was verified with two independent programs:

- a breadth-first-search girth computation (girth = 5);
- `verify.py` (the common-neighbour criterion above).
