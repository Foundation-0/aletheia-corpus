# Bunkbed Conjecture

## Statement

For a finite graph $G$, let $G \square K_2$ be its bunkbed graph with layers $G_0, G_1$ and vertical edges $\{v_0, v_1\}$. Under independent bond percolation, the conjecture claimed $\mathbb{P}(u_0 \leftrightarrow v_0) \ge \mathbb{P}(u_0 \leftrightarrow v_1)$ for all $u, v \in V(G)$.

## Why It Matters

**Refuted** (Gladkov, Pak, Zimin, *PNAS* 2025) by an explicit finite counterexample graph.

## Current State

**Statement formalised** (`bunkbedGraph` via `SimpleGraph.fromRel`, `connProb` with `connProb_self`, `connProb_nonneg`, `connProb_le_one`, `connProb_symm`, and `bunkbed_eq_vertices`, all-random `BunkbedConjecture`, fixed-post `connProbFixedPosts` / `BunkbedConjectureFixedPosts`, and `connProb_factor_of_disjoint_edges`, `reachable_cut_vertex_iff`, `connProb_cut_vertex`, `connProb_split_edge`, and `reachable_insert_edge_iff_contract` in [`BunkbedFactorisation.lean`](../PostMillenniumProblems/Combinatorics/BunkbedFactorisation.lean), and the 52-state Algorithm 2 DP for `H54` (`h54_edge_count`, `bell5_eq_52`, `#eval` mass conservation `2^130` and exact gap `-44048346544912417043202761606423595644343`) in [`H54DP.lean`](../PostMillenniumProblems/Combinatorics/H54DP.lean), and `H54` / `h54_spoke_count_eq` in [`H54Correctness.lean`](../PostMillenniumProblems/Combinatorics/H54Correctness.lean), `sorry`-free). Externally, Tomás Correia formalised exact 54-vertex (`H54`) and planar 57-vertex (`P57`) counterexamples to the fixed-post model in Lean 4 (`Bunkbed54v`, Zenodo `10.5281/zenodo.25114707`, verified by the Palomar Registry).

## What Would Have to Be True to Finish

Importing or reproducing a verified finite counterexample (such as `H54` or `P57` from `Bunkbed54v`) against this repository's `BunkbedConjectureFixedPosts` definition.

## Lean File

[`PostMillenniumProblems/Combinatorics/BunkbedConjecture.lean`](../PostMillenniumProblems/Combinatorics/BunkbedConjecture.lean)
