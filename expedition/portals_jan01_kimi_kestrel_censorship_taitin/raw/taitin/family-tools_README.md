# Family tools — twenty-one families, one working tool each

**Ali Sheikh — co-authored Humanity**

Each family below is a complete package: a closure map of the family,
one working tool, the declaration written before the run, the measured
results, a report, try-and-avoid notes, and reservations last. Every
tool is Python 3, standard library only, and every number reruns with
the verifier named in its row.

| # | Family | Tool | Verify |
|---|---|---|---|
| 01 | [Subset sum](families/01-subset-sum/) | `family_tool.py` | `python3 experiment.py` |
| 02 | [SAT](families/02-sat/) | `sat_family.py` | `python3 verify.py` |
| 03 | [Knapsack](families/03-knapsack/) | `knapsack_tool.py` | `python3 run.py` |
| 04 | [Shortest path](families/04-shortest-path/) | `shortest_path.py` | `python3 verify.py` |
| 05 | [Flow](families/05-flow/) | `flow_tool.py` | `python3 verify.py` |
| 06 | [Factorization](families/06-factorization/) | `factor_tool.py` | `python3 verify.py` |
| 07 | [Matching](families/07-matching/) | `matching_tool.py` | `python3 verify.py` |
| 08 | [TSP](families/08-tsp/) | `tsp_tool.py` | `python3 run.py` |
| 09 | [Set cover](families/09-set-cover/) | `set_cover.py` | `python3 verify.py` |
| 10 | [Scheduling](families/10-scheduling/) | `scheduling_family.py` | `python3 verify.py` |
| 11 | [Network cuts](families/11-network-cuts/) | `cuts_tool.py` | `python3 run.py` |
| 12 | [Graph colouring](families/12-graph-colouring/) | `graph_coloring.py` | `python3 verify.py` |
| 13 | [Number partitioning](families/13-number-partitioning/) | `partition_tool.py` | `python3 run.py` |
| 14 | [Matrix multiplication](families/14-matrix-multiplication/) | `matrix_mult.py` | `python3 verify.py` |
| 15 | [Hamiltonian](families/15-hamiltonian/) | `hamiltonian.py` | `python3 verify.py` |
| 16 | [Closest pair](families/16-closest-pair/) | `closest_pair.py` | `python3 verify.py` |
| 17 | [Clique](families/17-clique/) | `clique.py` | `python3 verify.py` |
| 18 | [Vertex cover](families/18-vertex-cover/) | `vertex_cover.py` | `python3 verify.py` |
| 19 | [Steiner](families/19-steiner/) | `steiner.py` | `python3 verify.py` |
| 20 | [Bin packing](families/20-bin-packing/) | `bin_packing.py` | `python3 verify.py` |
| 21 | [ILP](families/21-ilp/) | `ilp.py` | `python3 verify.py` |

The first thirteen families also run in the browser:
[`../docs/index.html`](../docs/index.html) — pick a family, edit the
JSON input, run. `adapters.py` is the single JSON entry point the page
uses, over the copies in `tools/`; `python3 verify.py` checks all
thirteen examples and that the page embeds them byte for byte.
`families-light-astra-20261230.zip` is the light package of the first
thirteen: one note and one tool each, plus the cross-family table.

One reservation, once: browser input caps and a 20-second stop apply on
the page; larger instances belong to the same tools run locally.
