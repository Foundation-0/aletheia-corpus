Complete Blocker 4 (`scripts/verify_vpvnp_bss.py`) and update `README.md` in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

DO NOT edit any `.lean` files — all 6 Lean modules already build cleanly and pass `lake env leanchecker`!

1. **Fix `scripts/verify_vpvnp_bss.py` (Blocker 4 — remove circular self-check & verify the real `cnfToDGraph` reduction):**
   - Inspect lines 220–280 and 420–510 of `scripts/verify_vpvnp_bss.py`, AND inspect `cnfToDGraph` + `hcVerts` + `hcEdge` in `VPVNP/HamiltonianProjection.lean` (around lines 200–260) so the Python gadget matches Lean's EXACT vertex set and edge relation!
   - Replace the circular CNF→HC check around lines 441–450 (which constructed a graph from the union of `cyc_a`, `cyc_b`) with an **independent ground-truth implementation of `cnfToDGraph(n, clauses)`** plus an **independent brute-force directed Hamiltonian-cycle enumerator** (backtracking DFS from vertex 0, zero shortcuts!) tested on concrete SAT and UNSAT formulas:
     - `n=1`, 1-clause SAT `[[+0]]` (8 vertices, confirms exact directed HC exists and extracts `x0=True`)
     - `n=1`, 2-clause UNSAT `[[+0], [-0]]` (12 vertices, confirms ZERO directed HCs exist!)
     - `n=2`, 2-clause SAT `[[+0, +1], [-0, +1]]` (confirming SAT ↔ exists HC, and every enumerated HC extracts a valid satisfying assignment of the CNF!)
     - `n=2`, 3-clause UNSAT `[[+0], [-0, +1], [-1]]` (confirming ZERO directed HCs exist! Watch runtime: brute-force DFS from `spine 0` on small `n=1..2, m=1..3` graphs takes <10 ms because almost every vertex has out-degree 2!).
   - Also verify the exact `n=3` and `n=4` cycle-cover decompositions (`perm3_cycle_cover`, `det3_cycle_cover`, `perm4_eq_hcPolyOn_K4_add`, `det4_eq_neg_hcPolyOn_K4_add`) using exact `int` / `Fraction` arithmetic.
   - ZERO bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)`). Keep runtime fast (<2 seconds total!).
   - Verify all 3 R4 modes pass:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B scripts/verify_vpvnp_bss.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B scripts/verify_vpvnp_bss.py`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error scripts/verify_vpvnp_bss.py`

2. **Update `README.md` to match the final Lean files 100% accurately:**
   - Count exact public `theorem` counts in each of the 5 `VPVNP/*.lean` files and run exhaustive `#print axioms` across all public theorems so EVERY number and axiom breakdown in `README.md` is exact and freshly measured!
   - Document the newly proved theorems accurately:
     - `VPVNP/Bounded3CNF.lean`: `cycleClausesFor_copyConstant`, `splitCNF_sat_iff`, `weightedPoly_splitCNF` (still honestly noting that copy occurrence bound ≤ 3 is not yet proved in Lean if unproved).
     - `VPVNP/HamiltonianProjection.lean`: `cnfToDGraph`, `cnfToDGraph_complete`, `cnfToDGraph_sound`, `cnfToDGraph_sat_iff`, `cnfToDGraph_sat_example`, `cnfToDGraph_unsat_example`.
     - `VPVNP/Char2Preservation.lean`: `detList_eq_permList_of_char2` (general `n`), `S3_full`, `S4_full`, `perm3_cycle_cover`, `det3_cycle_cover`, `perm3_eq_hcPolyOn_K3`, `det3_eq_hcPolyOn_K3_of_char2`, `perm4_eq_hcPolyOn_K4_add`, `det4_eq_neg_hcPolyOn_K4_add`, `det4_eq_perm4_of_char2`.
     - `VPVNP/BSSExponentWall.lean` & `VPVNP/BSSTransferWall.lean`: exact BSS `4/3` exponent wall & transfer obstructions.
   - Keep honest scope disclaimers (no claim of unconditional `VP != VNP` or `P != NP`; no internal IDs or `[REDACTED_SECRET:unix_home_path]` paths).

3. **Write a concise receipt (`<=20` lines) to:**
   `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER4_README.md`.
