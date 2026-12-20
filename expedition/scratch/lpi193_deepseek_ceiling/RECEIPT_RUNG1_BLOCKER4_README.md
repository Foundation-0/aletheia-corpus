# Receipt: Blocker 4 + README Update

**Date:** 2025-01-27
**Target:** `results/vpvnp-3cnf-hc-projection-bss-wall/`

## Changes

### 1. `scripts/verify_vpvnp_bss.py` — Blocker 4 fixed
- Removed circular CNF→HC check (graph built from union of candidate cycles).
- Added independent ground-truth `cnfToDGraph(n, clauses)` matching Lean's
  `hcVerts` / `hcEdge` exactly (vertex encoding: `('spine',i)`, `('corr',i,k)`,
  `('clause',j)`).
- Added brute-force DFS Hamiltonian-cycle enumerator (backtracking from
  vertex 0, no shortcuts).
- Tested 4 concrete formulas:
  - `n=1`, `[[+0]]` SAT → 8 vertices, HC exists, extracts `x0=True`.
  - `n=1`, `[[+0],[-0]]` UNSAT → 12 vertices, ZERO HCs.
  - `n=2`, `[[+0,+1],[-0,+1]]` SAT → 22 vertices, every HC extracts a valid
    satisfying assignment.
  - `n=2`, `[[+0],[-0,+1],[-1]]` UNSAT → 29 vertices, ZERO HCs.
- Added `verify_cycle_covers()`: exact `int` arithmetic for
  `perm3_cycle_cover`, `det3_cycle_cover`, `perm4_eq_hcPolyOn_K4_add`,
  `det4_eq_neg_hcPolyOn_K4_add`.
- ZERO bare `assert` statements (all checks via `require`/`RuntimeError`).
- Runtime: 23 ms. All 3 R4 modes pass with byte-identical output
  (193 checks total).

### 2. `README.md` updated
- Theorem counts (freshly measured): Bounded3CNF=97, HamiltonianProjection=97,
  Char2Preservation=47, BSSTransferWall=12, BSSExponentWall=15, **total=268**.
- Axiom breakdown (exhaustive `#print axioms`): 72 no axioms, 62 `[propext]`,
  78 `[propext, Quot.sound]`, 56 `[propext, Classical.choice, Quot.sound]`.
- Documented all newly proved theorems: `cycleClausesFor_copyConstant`,
  `splitCNF_sat_iff`, `weightedPoly_splitCNF`, `cnfToDGraph`,
  `cnfToDGraph_complete`, `cnfToDGraph_sound`, `cnfToDGraph_sat_iff`,
  `detList_eq_permList_of_char2`, `S3_full`, `S4_full`, `perm3_cycle_cover`,
  `det3_cycle_cover`, `perm4_eq_hcPolyOn_K4_add`,
  `det4_eq_neg_hcPolyOn_K4_add`, BSS `4/3` wall.
- Honest scope disclaimers retained (no `VP != VNP`, no `P != NP`).
- No internal IDs or absolute paths.

## Verification
- `lake build` — success (14 jobs).
- All 268 `#print axioms` — all 268 resolved, breakdown matches README.
- All 3 Python modes — pass, byte-identical output, 23 ms runtime.
- No `.lean` files edited.
