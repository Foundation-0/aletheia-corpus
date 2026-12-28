# OPUS56_V40 report: simplicial topology, Sperner, surfaces, planarity

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

| Check | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1, `Init` only, no packages), clean | exit 0, 0 warnings, 27 s |
| `leanchecker --fresh -v SimplicialTopology` | exit 0, 94 s |
| `#print axioms` on every public theorem | **624 theorems, 0 forbidden** (178 axiom-free; 387 written as `theorem`, the rest generated from structures and definitions) |
| Axiom scan of all 2518 constants | only `propext`, `Classical.choice`, `Quot.sound` |
| Stored certificates | 138: 94 accepted (all 6 kinds), 44 refused (one per fault code) |
| Random mutants, Lean kernel against Python | **1200 of 1200 agree, fault code included**; 1171 refused, 29 still true; 40 of 44 codes occur |
| Three Python modes | exit 0, identical stdout, `c7c66e06ec2de530671b078ab5bcb5654d2f3848f07c2c7692faa41a0f7f70fb` |
| Negative controls | 6 of 6 false Lean claims refused; 6 of 6 tampered packages fail in Python |
| AST scan of both Python files | 0 floats, 0 asserts, 0 shadowed loop variables |
| Prose gate `--dupes --strict` | README 0/0, FINDINGS 0/0 |
| `SHA256SUMS` | 46 entries, verifies, no `.log`, digest `c1fb55cc5a96b99f3783bd3be8a2393aa62d6b5f8efbe8c5f6a8b16133c83fe5` |
| Hygiene | no `.lake/`, `__pycache__`, home paths, internal IDs, vendor names or em dashes |

## Pillars

1. `∂∂ = 0` over every commutative ring; Euler-Poincaré over every field; edge cut, stellar split and flip on actual complexes.
2. Sperner in 1D (all `n`) and 2D (all triangulated regions); no retraction; discrete and approximate Brouwer on `T_N` for all `N`.
3. Betti numbers of every connected closed surface over every field; `H₁` torsion exactly `Z/2` or none. Applied to S² (two models), T², RP², K². T² and K² agree modulo 2 and differ over the integers.
4. Planarity by MacLane's criterion: hereditary, `3V-6`, `2V-4`, degree at most 5, 6 colours, `K₅` and `K₃,₃` non-planar and critical.
5. `check_sound` covers all six kinds; `parity` is a kernel theorem.

## Two brief items needed a hypothesis or a definition

- **"Nonzero Z-2-cycle iff orientable" fails for disconnected surfaces.** Proved for connected ones; counterexample `cycle_without_orientation` (S² beside RP²).
- **`V - E + F = 2` for one graph does not give 6 colours**, since the induction needs all subgraphs. MacLane's criterion passes to subgraphs and is the definition used.

## Limits

- The mathematics is classical; attributions are from memory, no literature search was made.
- Cited, not proved: MacLane's equivalence with drawings, the classification theorem that names the surfaces, and that 7 vertices do not suffice for K².
- Checker completeness is not proved. Parity covers the 1338 listed rows only.
- Smith normal form is computed in Python; Lean proves the torsion results directly.
