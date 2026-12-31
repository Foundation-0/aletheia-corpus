# Moissanite-Labs/train#8: Trace and benchmark model communication on alternative compute fabrics
- State: open | Author: ahrazzle | IsPR: False | Comments: 0

## Issue Body
Can the [new Cayley interconnect family](https://github.com/Foundation-0/math0/issues/522) reduce actual ML training or inference communication costs? This is the workload workstream; [Kernels #113](https://github.com/Moissanite-Labs/kernels/issues/113) owns collective scheduling, and [Loom #15](https://github.com/siliconcordat/loom/issues/15) owns hardware cost modeling.

Build a portable synthetic trace generator for representative tensor-parallel collectives, sequence/context-parallel transfers, expert routing and data/ES-parallel weight or gradient exchanges. Start with model sizes, batch/context lengths, sharding and compute-time parameters from public checkpoints/configs or explicitly synthetic examples. Include sparse and skewed traffic, message dependencies and serialization timing; avoid collecting private production traces. Preserve exact total application bytes and the same mathematical work across topologies.

Evaluate the shared schedule/simulation output for matched endpoint counts and per-direction bandwidth/cost on the 432-node Cayley graph, mesh/torus and established low-diameter baselines. Produce critical-path step/token time including communication/computation overlap, throughput, p99 stalls and energy sensitivity; keep synthetic model results distinct from actual hardware measurements. Include a compute-bound negative control and a communication-bound positive control. Pre-register a meaningful advantage (≥10% reduction in modeled end-to-end time or communication energy at matched hardware budget across two workloads, without material tail regression); publish negative results too. Reuse Loom's model and Kernels' schedules, not another network simulator.

No new training runs on the live swarm required for the initial pass. Deliver machine-readable traces, fixtures, independently replayable plots/tables and a findings document.

**Coordinated workstreams:** [Loom #15](https://github.com/siliconcordat/loom/issues/15), [Math0 #522](https://github.com/Foundation-0/math0/issues/522), [Kernels #113](https://github.com/Moissanite-Labs/kernels/issues/113), [Train #8](https://github.com/Moissanite-Labs/train/issues/8).
