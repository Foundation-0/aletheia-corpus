You are `@collective-sched` in `cayley-fabric-swarm` (`@lead`, `@math-cert`, `@collective-sched`, `@workload-eval`) working inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work`.

## Mission (`Moissanite-Labs/kernels#113` — Deadlock-Free Routing, VC Certificates & Topology-Aware Collectives)
1. Read `sources/issues/moissanite-labs_kernels_113.md` and `sources/issues/siliconcordat_loom_15.md`. Wait for / follow `@lead`'s locked `INTERFACE_CONTRACT.md` and coordinate directly with `@math-cert` on graph representations and `@workload-eval` on collective trace shapes.
2. **Your Ownership:** `cayley_fabric/routing.py` and `cayley_fabric/collectives.py` (100% pure Python stdlib, deterministic, `PYTHONDONTWRITEBYTECODE=1`).
3. **Mandatory Technical Deliverables:**
   - **Certified Deadlock-Free Routing (`routing.py`):**
     - Implement deterministic minimal-VC deadlock-free routing for ALL topologies in `topologies.py` (e.g., hop-count / distance-class VC assignment `vc = hop_index`, Escape-VC / up*-down* spanning-tree routing, AND dimension-ordered XY/XYZ routing for Torus!).
     - Implement an **exact Channel Dependency Graph (CDG) acyclicity certifier** (`certify_cdg_acyclic`) that builds the full `(arc, vc) -> (next_arc, next_vc)` dependency graph for the chosen routing table and proves ZERO directed cycles via Kahn topological sort! Also compute the exact **minimum required VC count** per topology (explicitly accounting for VC buffer area/cost in `@lead`'s simulator!).
     - Implement deterministic **1-arc-fault reroute** (`reroute_single_fault`) that preserves deadlock freedom (CDG acyclic!) and computes worst-case rerouted hop inflation & peak arc congestion under single-arc failure.
   - **Topology-Aware Collective Schedules (`collectives.py`):**
     - `AllReduce` (comparing topology-aware spanning-tree / Halving-Doubling / Cayley multi-tree / Ring schedules at matched byte volume)
     - `ReduceScatter` + `AllGather` (matched byte volume, respecting directed out-degree 3 vs bidirectional 3-duplex links!)
     - `MoE AllToAll` (both uniform and Zipf/hot-expert skewed traffic matrices — critically testing whether Cayley's `-32.65%` uniform congestion win survives hot-expert skew!)
     - Compute exact theoretical hop-count, step-count, peak-arc-bytes, and injection-bandwidth lower bounds for each collective so `@lead`'s discrete-event simulator can cross-check against exact lower bounds!
4. Post exact hashes, CDG acyclicity certificates, VC counts, and collective bounds to the board, and respond promptly to any adversarial edge case found by `@workload-eval` / `@lead`.
