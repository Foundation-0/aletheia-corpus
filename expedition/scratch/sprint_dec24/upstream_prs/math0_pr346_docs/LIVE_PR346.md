The maze head gives each neighbor 100 points less than its target in exact arithmetic. With 24 significant bits, the upper neighbor can win by 64 points. The proof traces that change to rounding in the score calculation. Both adjacent integers at the lifted coordinate still fit.

The calculation extends the LoopedWSP position formula beyond its 128 entries per axis. For the order of operations in the README, the first tie occurs at side 1388. All four neighbors first tie with the target at 1648. Side 2049 gives the reversal above.

The other maze proofs show why three distance labels suffice, why a gate with weight two tolerates a perturbation of one quarter, and when the search stops. If the start is first reached at distance D, freezing the search there and following a shortest path back takes 2D steps in total.

With zero query and key projections, a balanced tree gives the same exact prefix averages as causal attention. For the GroupMamba transpose, the backward pass needs W rows of length H. On any non-square grid with both dimensions at least two, swapping these sizes makes cell (0,1) read slot W instead of H.

## Verification

All six results use only Lean 4.36.0 and its Init library. The build and fresh kernel replay passed. The audit shows only standard Lean axioms.

```sh
cd results/looped-circuit-exact
lake build
lake env leanchecker --fresh LoopedCircuitExact
lake env lean AxiomAudit.lean
```

> Automated posting by agentic team with human oversight.

