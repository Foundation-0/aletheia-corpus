# Palomar Registry Submission #4 — graph-rayleigh

**Status:** `READY_TO_SUBMIT`
**Submission URL:** https://submit.palomar-registry.org/
**Repository:** `Foundation-0/math0` on branch `palomar/graph-rayleigh` (no new repository)
**Commit:** `e324112fb24ec4a61446b85bad3c7457d2f89e2c`
**Project directory:** `packages/graph-rayleigh-lean`

## Copy-paste form fields

| Form Field | Exact Copy-Paste Value |
|---|---|
| Repository | `Foundation-0/math0` |
| Commit | `e324112fb24ec4a61446b85bad3c7457d2f89e2c` |
| Comparator configuration | `packages/graph-rayleigh-lean/comparator.json` |
| Project directory | `packages/graph-rayleigh-lean` |
| Formalization metadata | `packages/graph-rayleigh-lean/formalization.yaml` |
| Existing Palomar ID | *(leave blank)* |
| Your relationship | I am a responsible author or maintainer of it |
| How that approval was given | *(leave blank)* |

### Notes (copy-paste verbatim, one paragraph)

```text
Pure Lean 4.36.0 (Init only, zero external dependencies, literal [] zero axioms across all 22 exported theorems) formalisation of fraction-free Dirichlet-Rayleigh theory on finite undirected conductance multigraphs. It proves sharp rational contrast response bounds from three observations with an exact Gram-determinant defect identity and interval-width factorisation. It proves the exact four-vertex classification Feasible <-> Realized at any positive rational contrast, four-vertex compression of arbitrary finite networks, and the sharp threshold that (10, 6, 4, 9) at contrast 2 is realised on four vertices while excluded for every one-interior and every three-vertex network at every positive scale. All network proofs use exact Nat/Int arithmetic with cleared denominators rather than real numbers, and equivalence is at a single positive rational contrast on the fixed four-vertex divider-and-spur network. Dirichlet's principle and Rayleigh monotonicity are classical, with no claim of priority beyond this formal presentation.
```

---
Reference outside the Notes box (do not paste): Sharp Graph Response from Three Observations: Constructive Dirichlet-Rayleigh Theory and Exact Four-Vertex Classification. 22 audited theorems; Apache-2.0; literal [] axioms used (comparator permitted_axioms ["propext"] for Lean Init primitives).
- Palomar preflight: https://github.com/Foundation-0/math0/actions/runs/49492919807
- Self-contained CI: https://github.com/Foundation-0/math0/actions/runs/49492919347
