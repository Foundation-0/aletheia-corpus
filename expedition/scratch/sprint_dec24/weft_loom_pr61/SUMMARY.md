# SUMMARY — weft-loom #61 coordinator briefing

**Correction:** #61 is an ISSUE, not a PR (pulls/61 → 404). No commits/diff/reviews/comments.
- **Author:** ahrazzle (known peer). Opened 2026-12-27T11:34Z, open, 0 comments. Adjacent PRs #60/#62, same author, same day.
- **Title:** "Research proposal: graph-conditioned intelligence and reconfigurable neural inference"

## Core peer insight
Can intelligence live partly in inference-graph **topology**, not only weights? FPGA analogy:
operators = logic blocks; task graph G_x = reconfigurable interconnect over a frozen, hashed bank
of typed operators f_i(·;θ_i). Arms: A graph-native (no NN); B neural policy + exact checker; C graph as wiring (5 sub-arms); D math structure.

## Exact numbers / equations
- Marginal rank gain: Δr = rank([A_S ; A_e]) − rank(A_S); exact cut bounds + witnesses, small graphs.
- Prior note closure-causal-capacity.md: capacity = min cut (Menger); Jacobian rank ≤ capacity;
  demand = max target-Jacobian rank; capacity ≥ demand necessary. Its tests: demand 5, bar met at
  width 8 (C3 FAILED), 2 skills need width 12–16, pruning breaks bar at capacity still 8.
- Experiment: 9 matched ablation arms, ≥5 seeds, Pareto curves, no composite score.

## ML/RL routing
**YES — touches ML/RL** (neural policy + checker, frozen bank, adapters, topology/weight 2×2).
Route H4, not Opus 5.6 pure-math Stage 1. Arm D pure-math is narrow/subordinate.

## Top convergence hits (interpose: 1/7 pillars)
Only pure_math_formal hit (weak, lexical "certificate"). RAG top: Track S175e zero-backprop
midstack OOD; siliconcordat/weft; Track S163 ternary carving lockout; Moissanite-Labs/weft;
SiliInkling-2-Mini-FormA; Track S222 KV frontier. All EXACT_OPERATOR_VERIFIED.

## Kill gates (peer's own falsifier)
If rewiring with identical frozen weights cannot beat matched fixed/random graphs on held-out
compositional accuracy or resource efficiency → routing hypothesis fails. Gains vanishing under matched retrieval/context → not a new mechanism. Oracle-only gain = feasibility only.

## Recommended next strike
Draft design note + frozen preregistration + minimal CPU reference interpreter (typed graph
schema, deterministic exec log, independent exact checker, pos/neg fixtures) per handoff checklist;
run the 9-arm matched ablation CPU-first. Coordinate with Track S175e and siliconcordat/weft.
