# Receipt — Rung 1, Blocker 3 (CNF → directed HC soundness) — 2026-12-20

File: `results/vpvnp-3cnf-hc-projection-bss-wall/VPVNP/HamiltonianProjection.lean` (1294 lines, sha256 51b1c723b59d1580…, uncommitted on top of 8d36862)
Toolchain: Lean 4.36.0, no Mathlib. Forbidden tokens (sorry/admit/axiom/native_decide): none.

Added (all proved):
- Cycle API: `CycE`, `cycE_iff`, out/in existence + uniqueness, irreflexive, no 2-cycle (len ≥ 3); `cycSucc`/`cycPred` with `cycPred_cycSucc`, `cycSucc_cycPred`, `cycSucc_ne_cycPred`; `ham_count` (each vertex once), `ham_succ_edge`, `ham_pred_edge`.
- Buffer forcing: `hcEdge_buffer_in/out`, `buffer_pred_succ` ({pred,succ} = {corr i (k-1), corr i (k+1)}).
- Block argument: `block_fwd` (abstract), `dir_step` (dir at 3j+1 ↔ dir at 3j+4), `dir_const` (induction on j).
- `extractAssign` (succ (corr i 1) = corr i 2), `clause_witness`.
- `cnfToDGraph_sound`, `cnfToDGraph_sat_iff`, `cnfToDGraph_sat_example` (explicit 8-vertex cycle, `decide`), `cnfToDGraph_unsat_example` (via sat_iff). Module docstring updated.

Verification:
- `lake build --wfail`: RC=0, 0 warnings
- `lake env leanchecker VPVNP.HamiltonianProjection`: RC=0; `lake env leanchecker VPVNP`: RC=0
- `#print axioms VPVNP.cnfToDGraph_sat_iff`: [propext, Classical.choice, Quot.sound] (⊆ standard set; equal, not strict)

Notes: soundness does not use the hvars hypothesis (binder named `_hvars` for the linter). README.md lines 11/53 still say no CNF→HC reduction is formalized: stale, not edited.
