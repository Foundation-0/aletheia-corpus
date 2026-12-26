Focused Lean 4.36.0 + Python upgrade (Blockers 3 & 4 + README ONLY) in:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

`VPVNP/Bounded3CNF.lean` (`splitCNF_sat_iff`, `weightedPoly_splitCNF`) and `VPVNP/Char2Preservation.lean` (`detList_eq_permList_of_char2`, `perm3/det3/perm4/det4` ↔ `hcPolyOn` cycle-cover decompositions) are ALREADY verified and committed. Do NOT break any existing exports in `Bounded3CNF.lean`, `Char2Preservation.lean`, `BSSExponentWall.lean`, or `BSSTransferWall.lean`.

Complete these three items cleanly:

1. **Blocker 3 — `VPVNP/HamiltonianProjection.lean` (Genuine Bidirectional CNF → Directed Hamiltonian Cycle Reduction):**
   - Keep ALL existing definitions and theorems (`DGraph`, `isHamCycle`, `hcPolyOn`, `K3`, `K4`, etc.) intact so `Char2Preservation.lean` continues to compile untouched.
   - Add a clean, non-vacuous, Pure-`Init` formalization of the classic **CNF → Directed Hamiltonian Cycle gadget reduction** (standard variable corridors with left-to-right = `true` and right-to-left = `false` traversals, plus one clause vertex `c_j` per clause `j` with detour arcs `(u, c_j)` and `(c_j, v)` attached to adjacent corridor nodes for each literal occurring in clause `j`, using standard 2-step spacing / buffer nodes between clause attachment points so a Hamiltonian cycle cannot jump from one variable corridor to another through a clause vertex!).
   - Prove BOTH directions in Lean (zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero vacuous hypotheses):
     - **Forward direction (Completeness):** For every CNF formula `Φ` over `n` variables and `m` clauses (`Fin n` / `Nat` indexed, non-empty clauses or general CNF where each clause has a true literal under `a`), if `cnfEval a Φ = true`, construct an explicit directed Hamiltonian cycle `γ` in the gadget graph `cnfToDGraph Φ` (satisfying `isHamCycle (cnfToDGraph Φ) γ = true`, or matching the exact `DGraph` Hamiltonian-cycle predicate!).
     - **Reverse direction (Soundness):** For EVERY directed Hamiltonian cycle `γ` of `cnfToDGraph Φ` (arbitrary cycle, not restricted to a special form!), prove that:
       1. `γ` must traverse every variable corridor consistently in a single direction (defining a Boolean assignment `extractAssign γ`), AND
       2. Visiting each clause vertex `c_j` forces its predecessor/successor corridor edges to match a literal of clause `j` that evaluates to `true` under `extractAssign γ`, hence `cnfEval (extractAssign γ) Φ = true`!
     - Package the full equivalence theorem: `cnfSat Φ ↔ ∃ γ, isHamCycle (cnfToDGraph Φ) γ = true` (plus an explicit non-vacuous witness evaluation on concrete SAT and UNSAT 3-CNF formulas!).
   - Keep the gadget graph indexing super clean (e.g., an explicit inductive/tagged vertex type mapped bijectively to `Nat`, or direct structured `DGraph` with clean `DecidableEq`!) so both completeness and soundness proofs are concise, rock-solid, and compile fast.

2. **Blocker 4 — `scripts/verify_vpvnp_bss.py` (Remove Circular Self-Check & Verify the Real Reduction):**
   - Replace the circular check around lines 441–450 (which previously constructed the graph as the union of `cyc_a`, `cyc_b`) with an independent Python implementation of the EXACT `cnfToDGraph` gadget construction from `HamiltonianProjection.lean` + an independent brute-force directed Hamiltonian-cycle enumerator on multiple concrete SAT and UNSAT 3-CNF formulas (verifying `SAT ↔ exists directed HC`, and confirming that every enumerated HC extracts a valid satisfying assignment!).
   - Also keep/check the `weightedPoly_splitCNF` and `perm3/det3/perm4/det4 ↔ hcPolyOn` exact-`int`/`Fraction` checks. Zero bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)`).

3. **Update `README.md` & Run Full Verification:**
   - Update `README.md` so EVERY theorem name, module theorem count, axiom breakdown, and scope disclaimer matches the final Lean files 100% accurately (keep honest disclaimers: e.g., copy occurrences ≤ 3 is not formalized if still unproved; no claim of unconditional `VP != VNP` or `P != NP`).
   - Run full verification inside `results/vpvnp-3cnf-hc-projection-bss-wall`:
     - `lake build --wfail` (RC=0, 0 warnings)
     - `lake env leanchecker` on ALL 6 modules (`VPVNP.Bounded3CNF`, `VPVNP.HamiltonianProjection`, `VPVNP.Char2Preservation`, `VPVNP.BSSExponentWall`, `VPVNP.BSSTransferWall`, `VPVNP`) — all RC=0
     - Exhaustive `#print axioms` check across all exported theorems (strictly subset of `{propext, Classical.choice, Quot.sound}`)
     - 3× R4 Python (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) all RC=0
     - Hygiene `rg` check (zero `sorry`, `admit`, custom `axiom`, `opaque`, `native_decide`, `implemented_by`, `[REDACTED_SECRET:unix_home_path]`, internal IDs)
   - Remove any temporary scratch files. DO NOT commit or push (coordinator handles commit, blinded cross-family audit, and PR).
   - Write a concise receipt (`<=25` lines) to:
     `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_BLOCKER3_4.md`.
