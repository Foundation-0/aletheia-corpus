# Hadwiger's Conjecture

## Statement

Every loopless graph with chromatic number $\chi(G) \ge k$ contains $K_k$ as a minor.

> [!NOTE]
> This is **Hadwiger's graph-minor conjecture**, distinct from the **Hadwiger-Nelson problem** (row 13, chromatic number of the unit-distance plane).

## Why It Matters

Open for $k = 5$ and $k = 6$ ($k = 4$ is equivalent to the Four-Color Theorem; $k = 2$ is immediate).

## Current State

**`k = 2` and `k = 3` proved** (`hadwiger_two`, `odd_closed_walk_of_not_two_colorable`, `odd_cycle_of_odd_closed_walk`, `minor_k3_of_odd_cycle`, and `hadwiger_three` proved `sorry`-free for arbitrary, including infinite, graphs). `k = 4` (Four-Color Theorem) and `k = 5, 6` remain open here.

## What Would Have to Be True to Finish

Formalisation of graph minors and the $k \le 3$ cases, plus a refereed, human-readable proof for all $k$.

## Lean File

[`PostMillenniumProblems/Combinatorics/HadwigerConjecture.lean`](../PostMillenniumProblems/Combinatorics/HadwigerConjecture.lean)
