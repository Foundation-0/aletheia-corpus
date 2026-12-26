## Summary

Adds a self-contained Pure-`Init` Lean 4.36.0 formalization and independent Python verifier under `results/vpvnp-3cnf-hc-projection-bss-wall/` covering four algebraic/combinatorial components around bounded-occurrence 3-CNF splitting, directed Hamiltonian cycle reductions, characteristic-2 determinant/permanent collapse, and the BSS real-number $4/3$ exponent wall:

1. **`VPVNP/Bounded3CNF.lean` (97 theorems):** Bounded-occurrence variable-splitting construction `splitCNF`, copy-constancy edge characterization (`cycleClausesFor_copyConstant`), genuine bidirectional satisfiability equivalence (`splitCNF_sat_iff`), and exact weighted-polynomial identity (`weightedPoly_splitCNF`) over an arbitrary commutative ring `CRing R`.
2. **`VPVNP/HamiltonianProjection.lean` (97 theorems):** Explicit total spine + `L = 3m + 2` interior-buffer corridor gadget reduction `cnfToDGraph`, forward completeness (`cnfToDGraph_complete` via strictly increasing `hcKey` walk), full backward soundness (`cnfToDGraph_sound` for arbitrary Hamiltonian cycles via `block_fwd` / `dir_step` / `dir_const` induction), bidirectional equivalence (`cnfToDGraph_sat_iff`), plus kernel-checked SAT (`cnfToDGraph_sat_example`, 8 vertices) and UNSAT (`cnfToDGraph_unsat_example`) witnesses.
3. **`VPVNP/Char2Preservation.lean` (47 theorems):** General-`n` characteristic-2 sign-invariance (`detList_eq_permList_of_char2`, zero axioms), certified-complete signed permutation tables `S3_full` and `S4_full`, exact cycle-cover decompositions (`perm3_cycle_cover`, `det3_cycle_cover`, `perm4_eq_hcPolyOn_K4_add`, `det4_eq_neg_hcPolyOn_K4_add`), and zero-diagonal characteristic-2 permanent/determinant identities.
4. **`VPVNP/BSSWall.lean` & `VPVNP/BSSAlgebraic.lean` (27 theorems):** Exact rational arithmetic and structural lemmas documenting the $4/3$ exponent wall in the algebraic BSS setting.
5. **`scripts/verify_vpvnp_bss.py`:** Independent Python implementation of `cnf_to_dgraph` + exhaustive backtracking DFS Hamiltonian-cycle enumerator on concrete SAT and UNSAT instances, plus K3/K4 cycle-cover checks (193 checks, zero bare `assert`s).

## Scope & Honest Accounting

- **Proved in Lean 4.36.0 (268 theorems, zero external dependencies):** `splitCNF_sat_iff`, `weightedPoly_splitCNF`, `cnfToDGraph_sat_iff`, `detList_eq_permList_of_char2`, `S3_full`/`S4_full` cycle-cover decompositions, and BSS $4/3$ wall lemmas.
- **Not claimed / out of scope:** Does **not** prove $\mathrm{VP} \neq \mathrm{VNP}$, $\mathrm{P} \neq \mathrm{NP}$, or unconditional BSS lower bounds; the occurrence-$\le 3$ degree bound on `splitCNF` is verified computationally in Python on 4 concrete instances (not yet proved as a general Lean theorem), and no polynomial-size bound on `cnfToDGraph` is claimed in Lean.

## Verification

- `lake build --wfail`: 14/14 jobs, 0 warnings, `warningAsError = true`, `autoImplicit = false`, zero external packages in `lake-manifest.json`.
- `lake env leanchecker`: 6/6 modules `PASS` (`VPVNP`, `VPVNP.Bounded3CNF`, `VPVNP.HamiltonianProjection`, `VPVNP.Char2Preservation`, `VPVNP.BSSWall`, `VPVNP.BSSAlgebraic`).
- Exhaustive `#print axioms`: 268/268 theorems strictly within standard Lean axioms (`72` none, `62` `[propext]`, `78` `[propext, Quot.sound]`, `56` `[propext, Classical.choice, Quot.sound]`); zero `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, `partial`, `implemented_by`, or `extern`.
- Independent Python verification: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all pass (`193/193` checks, byte-identical output, 0 bare `assert`s).
- Independent cross-family read-only source audit: `PASS` across all four Lean/Python modules and README scope table.
