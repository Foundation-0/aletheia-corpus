You are `@math-cert` in `cayley-fabric-swarm` (`@lead`, `@math-cert`, `@collective-sched`, `@workload-eval`) working inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi437_brainstorm5/cayley_fabric_work`.

## Mission (`Foundation-0/math0#522` — Exact Graph/Cayley/Kautz Structural Certificates)
1. Read `sources/issues/foundation-0_math0_522.md`, `sources/issues/siliconcordat_loom_15.md`, `sources/interconnects/d_3_6.json`, and wait for / adhere strictly to `@lead`'s locked `INTERFACE_CONTRACT.md` (proactively inspect the 20 JSONs in `sources/interconnects/` and post your schema/topology findings to `@lead` immediately!).
2. **Your Ownership:** `cayley_fabric/topologies.py` and `cayley_fabric/math_certs.py` (100% pure Python stdlib, exact `int` / `fractions.Fraction`, ZERO floats in exact combinatorial certificates, `PYTHONDONTWRITEBYTECODE=1`).
3. **Mandatory Exact Computations & Replications:**
   - **Exact Witness Replication:** Load `sources/interconnects/d_3_6.json` (`432`-node directed Cayley graph of $AGL(2,3)$, out-degree 3, diameter 6) AND construct the matched `N=432` generalized Kautz digraph (`x -> (-3x - i) mod 432` for `i in {1,2,3}`). Independently verify and reproduce exact equal-split shortest-path all-to-all peak arc load (`775.5` on `432` $AGL(2,3)$ Cayley vs `1151.5` on `432` generalized Kautz = `-32.65%`!) in exact `Fraction` arithmetic!
   - **Matched-Budget Baselines (Exact Graph Constructors):** Build matched-size & matched-port baselines for `N=432` (and scalable sizes from `sources/interconnects/`, e.g. `d_3_3`, `d_3_5`, `d_3_6`, `d_3_8`, `d_4_6`, plus undirected `u_5_5`, `u_6_5`, `u_9_3`, etc.):
     - `432` $AGL(2,3)$ Cayley (directed, out-deg 3 = 3 TX + 3 RX unidirectional ports per node, AND also check symmetric/duplex accounting!)
     - `432` Generalized Kautz (directed, out-deg 3)
     - `432` Matched 3D Torus (`6x8x9`, 3 bidirectional dimensions = 6 unidirectional ports = exact 3 TX + 3 RX port match!) and 2D/3D Folded/Mesh variants
     - `432` Deterministic Regular Random / Cayley-Abelian (`Z_432` circulant / 3-out deterministic expander) baseline
     - Scalable Pareto sweep across selected `#478` interconnects in `sources/interconnects/` (report exact `N`, degree, diameter, avg shortest path, peak equal-split arc load).
   - **Exact Structural Certificates (`math_certs.py`):**
     - Exact BFS all-pairs shortest-path distribution (diameter, exact average path length as `Fraction`, eccentricity, symmetry/vertex-transitivity check).
     - Exact equal-split shortest-path arc congestion (max, mean, min, Gini/imbalance ratio as exact `Fraction`).
     - Exact arc-connectivity $\lambda$ (via exact max-flow / Edmonds-Karp on unit capacities) and vertex-connectivity $\kappa$ lower/exact bounds (for vertex-transitive graphs or exact sampled/full cut checks).
     - Exact 1-fault and targeted 2-fault survival (connectedness, exact worst-case 1-arc-fault diameter across critical/all orbits, and exact 1-node-fault diameter!).
     - Exact bisection / directed expansion lower-and-upper bounds (balanced cut / quotient conductance).
4. Post exact hashes and verified numbers to the board, freeze once `@lead` approves, and promptly fix any adversarial finding raised by `@workload-eval` and confirmed by `@lead`.
