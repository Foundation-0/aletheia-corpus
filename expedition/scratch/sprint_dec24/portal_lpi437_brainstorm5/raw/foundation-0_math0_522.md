# Foundation-0/math0#522: Degree–diameter constructions for compute fabrics: bandwidth, resilience and scalable families
- State: open | Author: ahrazzle | IsPR: False | Comments: 0

## Issue Body
Follow up [#478](https://github.com/Foundation-0/math0/pull/478) with mathematical certificates useful for AI interconnect design. Handoff: [Loom #15](https://github.com/siliconcordat/loom/issues/15) (hardware analysis), Moissanite-Labs/kernels (collective/routing algorithms), Moissanite-Labs/train (workload traces).

Start from the [432-node AGL(2,3) witness](https://github.com/Foundation-0/math0/blob/2cdcd754/studies/cayley-degree-diameter-and-cages-wave2/results/interconnects/d_3_6.json), blob `1b942c333fd1edb04841755f5bbaaecef571a48c`. Independently replayed BFS: distance counts (1,3,9,26,75,173,145), mean shortest distance 2134/431, max 6. Single-vertex removal at vertex 0 yields diameter 7 and no unreachable ordered pairs; vertex-transitivity extends this result to any vertex. Three incoming and three outgoing arcs per node, no reciprocal arcs. The [336-node symmetric comparator](https://quantavane.com/achievements/vertex-symmetric-digraphs/vsd-3-6/) gives a 28.57% vertex-count improvement under the same directed-degree/diameter constraints, not an application speedup or proof of optimality.

**Research deliverables**
- Certify edge and vertex connectivity, worst-case diameter under one/two faults, cut/expansion bounds, directed bisection and shortest-path multiplicities. Compute balanced route congestion for representative permutations; distinguish bounds from heuristic estimates.
- Compare the whole #478 family and investigate scalable Cayley/Schreier constructions at realistic node counts, including bidirectional degree budgets. Seek Pareto improvements, not just maximal vertex count; compare dated witnesses under identical graph classes.
- Export canonical adjacency/generator lists and graph metrics, exact certificates and independently replayable scripts. Respect distinct incoming/outgoing bandwidth in all exports.
- Pass promising families to Loom. Keep hardware timing, power, layout and application throughput claims outside this pure-math issue unless independently established.

**Loom handoff (hardware study):** evaluate a finite-buffer, packet-level or analytical model at matched endpoint counts, per-direction bandwidth, link cost and area; model physical layout and link distance, deadlock freedom, congestion, faults and energy. Compare mesh/torus, random regular and established low-diameter baselines; use Train's synthetic transformer workloads and Kernels' collective algorithms. Measure p50/p99 latency, saturation throughput, energy/byte and end-to-end critical-path time; pre-register at least a 10% modeled energy or time win on two workloads at matched budget with no substantial tail regression. Treat negative results as useful. No real hardware performance claim without calibration. 

**Coordinated workstreams:** [Loom #15](https://github.com/siliconcordat/loom/issues/15), [Math0 #522](https://github.com/Foundation-0/math0/issues/522), [Kernels #113](https://github.com/Moissanite-Labs/kernels/issues/113), [Train #8](https://github.com/Moissanite-Labs/train/issues/8).
