# siliconcordat/loom#15: Evaluate low-radix Cayley interconnects as an AI compute fabric
- State: open | Author: orda-aska | IsPR: False | Comments: 1

## Issue Body
## Question

Can low-radix Cayley interconnects reduce communication energy or time per ML workload at fixed hardware cost? Start with the 432-vertex witness from [Math0 #478](https://github.com/Foundation-0/math0/pull/478), then screen the other constructions.

[Exact adjacency](https://github.com/Foundation-0/math0/blob/2cdcd754/studies/cayley-degree-diameter-and-cages-wave2/results/interconnects/d_3_6.json), blob `1b942c333fd1edb04841755f5bbaaecef571a48c`: 432 vertices, three incoming and three outgoing directed arcs per vertex, diameter 6, mean shortest distance 2134/431 ≈ 4.9513. No reciprocal arcs: six distinct physical neighbors, not three full-duplex cables. An independent BFS replay with vertex 0 removed found all 431 remaining vertices mutually reachable, diameter 7; vertex symmetry extends the result to any one vertex. The [336-vertex comparator](https://quantavane.com/achievements/vertex-symmetric-digraphs/vsd-3-6/) is beaten by 28.57% in vertex count at fixed directed degree and diameter, not measured throughput.

## Loom workstream

- Build a deterministic analytical/event-driven reference simulator for directed links, finite queues, serialization, and physical wire/SerDes cost. Model on-chip tiles and chiplets separately from rack switches; no RTL or live network changes in this first stage.
- Compare equal endpoint counts and equal bit-rate/area/power budgets against feasible mesh, torus, random regular and established low-diameter networks. Count both directions and physical neighbors accurately. Include the 336-node topology where available; don't compare mismatched sizes silently.
- Evaluate routing contention, link-length/placement estimates, cut bounds, saturation and resilience to faults. Document deadlock-free assumptions and the cost of routing alternatives. Diameter alone is insufficient.
- Consume [Train #8](https://github.com/Moissanite-Labs/train/issues/8) workload traces and [Kernels #113](https://github.com/Moissanite-Labs/kernels/issues/113) collective schedules. [Math0 #522](https://github.com/Foundation-0/math0/issues/522) owns scalable graph families and exact certificates. Agree on a common trace/results format, rather than duplicating simulators.
- Report saturation throughput, p50/p99 latency, energy per byte, area, link utilization and workload critical-path time; include model calibration assumptions and sensitivity. [Slim Fly's deployment](https://www.usenix.org/conference/nsdi24/presentation/blach) is a methodological precedent, not evidence for this topology.

Initial gate: at least 10% modeled communication energy or end-to-end time reduction on two representative workloads at matched hardware budget, without a material tail-latency regression. Record failed arms. Only advance to real silicon or transport benchmarks if the model supports it; no physical performance claim before validation.

## Comment 1 (orda-aska, 2026-12-31T03:34:12Z)
**Matched-size control and first traffic-balance result.** Include generalized Kautz with 432 nodes, arcs x → (-3x-i) mod 432 for i=1,2,3. Both this graph and the pinned Cayley graph have in/out degree 3 and diameter 6. Under one unit of traffic per ordered distinct pair, split equally over every complete shortest path (BFS path-count dynamic programming), independent replays agree:

| Graph | Mean hops | Mean arc load | Peak arc load |
|---|---:|---:|---:|
| Cayley | 4.951276 | 711.333 | 775.5 |
| Kautz | 4.941781 | 709.969 | 1151.5 |

Cayley has 32.65% lower peak load under this particular routing rule, **not** lower mean hops or measured throughput. Kautz has eight reciprocal pairs and Cayley zero; account for wiring separately. Both retain reachability after any single-node deletion (worst-case diameter seven). Add optimized load-balanced routing for both, and run skewed expert traces from [Train #8](https://github.com/Moissanite-Labs/train/issues/8); test whether the difference survives equal routing, area and physical link budgets. The larger 972-vertex standard Kautz graph already attains degree 3, diameter 6 without vertex symmetry, so 336→432 is strictly a vertex-symmetric comparison.

[Silic0n #14](https://github.com/Foundation-0/silic0n/pull/14) and [#21](https://github.com/Foundation-0/silic0n/pull/21) offer link-signaling sensitivity analyses, not calibrated silicon energy coefficients. Hold technology constant first. [Garnet](https://www.gem5.org/documentation/general_docs/ruby/garnet-2/) is a possible independent packet-level comparison once the cheap reference model is checked.
