# Moissanite-Labs/kernels#113: Collective communication schedules for sparse Cayley interconnects
- State: open | Author: ahrazzle | IsPR: False | Comments: 0

## Issue Body
Research task, not a production GPU architecture change. Coordinate with [Math0 #522](https://github.com/Foundation-0/math0/issues/522) for exact graphs and graph certificates, [Loom #15](https://github.com/siliconcordat/loom/issues/15) for cost/latency simulation, and Train for workload traces.

Use the 432-node degree-3 directed Cayley graph from Math0 #478 as a first test. It has six distinct physical neighbors per vertex (3 in, 3 out), diameter 6 and mean distance 4.95. The 336→432 improvement is in node count at fixed degree and diameter, not speed.

Implement a small reference scheduling and collective simulator: all-reduce, reduce-scatter/all-gather, and expert all-to-all. Compare shortest-path schedules, topology-aware spanning trees and contention-balanced schedules under the same directional link capacities and router model. Compare mesh/torus, random regular, and established collectives including ring and trees; match endpoint counts, bytes moved, and hardware budgets. Test uniform and skewed expert assignments, message sizes, burstiness and single-node failure. Require exact payload accounting, reproducible scheduling, and explicit deadlock/forward-progress assumptions. Output per-link load, makespan, peak contention and latency distribution; differentiate isolated collective time from end-to-end model time.

Keep the first experiment software-only on synthetic traffic; do not alter any running hardware or claim a speedup from a graph-only result. Share the trace schema and reference schedules with Loom and Train. Port to real supported transports only after a clear modeled advantage on two representative workloads (target ≥10% modeled critical-path or energy reduction at matched budget, without material tail regression).

**Coordinated workstreams:** [Loom #15](https://github.com/siliconcordat/loom/issues/15), [Math0 #522](https://github.com/Foundation-0/math0/issues/522), [Kernels #113](https://github.com/Moissanite-Labs/kernels/issues/113), [Train #8](https://github.com/Moissanite-Labs/train/issues/8).
