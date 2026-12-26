Upgrade the Pure-Init Lean 4.36.0 + Python package at:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_vpvnp_3cnf_hc_projection/repo/results/vpvnp-3cnf-hc-projection-bss-wall`

to resolve ALL FOUR completeness blockers identified in the independent static audit, so the formalized package genuinely delivers its full title with ZERO vacuity, ZERO `sorry`/`admit`/`axiom`/`opaque`/`native_decide`, and 100% honest README accounting:

1. **Blocker 1 — `VPVNP/Bounded3CNF.lean` (Prove the `splitCNF` Copy-Constancy Converse & `weightedPoly` Preservation):**
   - Prove in Lean that EVERY satisfying assignment of `splitCNF` is copy-constant on every split variable's implication cycle (via clean induction around the directed implication cycle `x_0 -> x_1 -> ... -> x_{k-1} -> x_0` encoded by the 2-clauses!).
   - Deduce the full bidirectional theorem `splitCNF_sat_iff` (an assignment satisfies `splitCNF φ` iff it is the lift of a satisfying assignment of `φ`) AND the exact `weightedPoly` preservation identity under `splitCNF` (no unproved converse!).

2. **Blocker 2 — `VPVNP/Char2Preservation.lean` (Exact Cycle-Cover Connection to `hcPolyOn`):**
   - Prove the exact cycle-cover decomposition connecting `perm3` and `det3` directly to `hcPolyOn` on `K3` (e.g., `perm3 A = a₀₀a₁₁a₂₂ + a₀₀a₁₂a₂₁ + a₁₁a₀₂a₂₀ + a₂₂a₀₁a₁₀ + hcPolyK3 A`, and for zero-diagonal adjacency matrices `aᵢᵢ = 0`, `perm3 A = hcPolyK3 A` AND in characteristic 2 `det3 A = hcPolyK3 A`!).
   - Also prove the general-`n` characteristic-2 permanent/determinant identity (`perm = det` over any `Char2` ring for arbitrary `n`, using the existing `List`/permutation definitions in Pure `Init`, plus the exact `n=4` zero-diagonal decomposition into 4-cycles (`hcPolyK4`) + pairs of disjoint 2-cycles!).

3. **Blocker 3 — `VPVNP/HamiltonianProjection.lean` (Genuine Bidirectional 3-CNF → Directed Hamiltonian Cycle Reduction):**
   - Formalize an actual, clean, non-vacuous reduction from bounded-occurrence 3-CNF formulas (with explicit variable gadgets / diamond chains and clause vertices / bypass edges, following Papadimitriou / Garey–Johnson / Valiant's projection framework) to directed graphs, proving BOTH:
     - **Forward direction (Completeness):** Every satisfying assignment induces an explicit directed Hamiltonian cycle on the constructed gadget graph.
     - **Reverse direction (Soundness):** Every directed Hamiltonian cycle of the constructed gadget graph forces consistent traversal of every variable gadget and visits every clause node via at least one true literal edge, inducing a satisfying assignment of the original 3-CNF formula!
   - Keep it Pure `Init` (Lean 4.36.0, fast compile) — make the gadget construction clean and modular so both forward and reverse inductions are rock-solid and readable.

4. **Blocker 4 — `scripts/verify_vpvnp_bss.py` (Remove Circular Self-Check & Test the Real Reduction):**
   - Replace the circular check around lines 441–450 with an independent ground-truth Python implementation of the EXACT gadget graph construction from `HamiltonianProjection.lean` and run an independent brute-force directed Hamiltonian-cycle enumerator on multiple SAT and UNSAT 3-CNF formulas (verifying `SAT <=> exists directed HC` AND exact cycle count / `hcPoly` evaluation!).
   - Keep zero bare `assert` statements (use explicit `if not ...: raise RuntimeError(...)`), exact `int`/`fractions.Fraction` only.

5. **Update `README.md`, Verify Everything, and Commit:**
   - Update `README.md` so every theorem name, count, scope statement, and disclaimer matches the upgraded Lean files 100% honestly (never claim unconditional `VP != VNP` or `P != NP`).
   - Verify inside `results/vpvnp-3cnf-hc-projection-bss-wall`:
     - `lake build --wfail` (0 warnings, RC=0)
     - `lake env leanchecker <Mod>` RC=0 on ALL 6 modules (`VPVNP.Bounded3CNF`, `VPVNP.HamiltonianProjection`, `VPVNP.Char2Preservation`, `VPVNP.BSSExponentWall`, `VPVNP.BSSTransferWall`, `VPVNP`)
     - Exhaustive `#print axioms` check on ALL exported theorems (strictly subset of `{propext, Classical.choice, Quot.sound}`)
     - 3× R4 Python (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) all RC=0
     - Hygiene `rg` check (`sorry|admit|axiom|opaque|native_decide|implemented_by|[REDACTED_SECRET:unix_home_path]|LPI-|EXP-Q|Track S|SOP-`) returns 0 hits
   - Amend the commit on `feat/vpvnp-3cnf-hc-p-projection-and-bss-wall` with BOTH `GIT_AUTHOR_*` and `GIT_COMMITTER_*` set to `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`. DO NOT push.
   - Write a concise receipt (`<=30` lines) to `$HOME/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_RUNG1_CLOSURE_UPGRADE.md`.
