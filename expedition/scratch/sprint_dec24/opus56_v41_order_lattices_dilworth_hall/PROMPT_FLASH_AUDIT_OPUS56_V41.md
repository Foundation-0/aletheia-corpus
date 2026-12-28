You are an independent blinded mathematical and software auditor. Do NOT speculate about author identity.

EXECUTION RULE (CRITICAL — READ FIRST):
- NEVER call `self.wait` or sleep/poll background processes!
- Run EVERY verification command synchronously inside consolidated bash commands (`&&` / `;`), completing cleanly in ~3–5 minutes!
- NEVER write `.lake/` or `__pycache__/` inside the source deliverable directory! Copy the deliverable to `/tmp/audit_v41_sandbox` (`cp -a`) for all builds and test runs, and delete `/tmp/audit_v41_sandbox` before finishing.

TARGET DELIVERABLE TO AUDIT (READ-ONLY SOURCE):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/deliverable/`

PRIMARY OUTPUTS TO WRITE:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/AUDIT_FLASH_OPUS56_V41_VERDICT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/SOP27_WHY_PEEL_OPUS56_V41.md`

PERFORM ALL 7 BLINDED AUDIT GATES RIGOROUSLY:
1. **Gate 1 (Manifest, Cleanliness & `apros`):**
   - In source deliverable, verify `sha256sum -c SHA256SUMS` (must be `33/33 OK`).
   - Verify ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log` in `SHA256SUMS`, ZERO `/home/` host paths, ZERO internal IDs (`OPUS56_*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, `Track S*`), ZERO model/vendor names, ZERO secrets.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py README.md RESULTS.md --dupes --strict` and confirm `0/0`.

2. **Gate 2 (Lean 4.37.1 Clean Rebuild & Independent Kernel Check in `/tmp/audit_v41_sandbox`):**
   - Verify `lean-toolchain` is `leanprover/lean4:v4.37.1` and `lakefile.toml`/`lake-manifest.json` have ZERO external dependencies (`Init`-only library; confirm `AxiomAudit.lean` only imports `Lean` for reflection auditing, while `OrderLatticeCombinatorics` itself is strictly `Init`-only).
   - Scan `OrderLatticeCombinatorics.lean` and `OrderLatticeCombinatorics/*.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `unsafe`, `implemented_by`, `extern` -> must be 0.
   - Run `lake build --wfail` (0 warnings, exit 0) AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v OrderLatticeCombinatorics` (exit 0).
   - Run `lake env lean AxiomAudit.lean` and confirm `329` public theorems, `117` axiom-free, `0` forbidden axioms across all constants (matching `axiom_audit.txt`).

3. **Gate 3 (Independent 3-Mode Python Execution, Lean Verdict Parity & CodeQL Hygiene in `/tmp/audit_v41_sandbox`):**
   - Run `src/verify.py` in all 3 modes (`PYTHONDONTWRITEBYTECODE=1`):
     * `python3 -I -B src/verify.py`
     * `python3 -I -O -B src/verify.py`
     * `python3 -I -B -W error src/verify.py`
     Verify exit code 0, byte-identical SHA-256 across all 3 modes (`28cdb8db...` claimed), `1,170/1,170` Lean==Python verdict & fault-code parity (170 stored + 1,000 random mutants hitting all 41 fault codes), and `7/7` tampered package rejections.
   - Run `lake env lean PrintVerdicts.lean` and verify Lean kernel verdicts match `lean_verdicts.txt` and Python.
   - AST scan of `src/verify.py`: 0 bare `assert`s, 0 shadowed nested loop variables (CodeQL), 0 float literals, stdlib-only imports.

4. **Gate 4 (Zero-Shared-Code Independent Mathematical Spot-Checks & Non-Vacuity):**
   - Write a short throwaway script `/tmp/audit_v41_zsc.py` (delete afterward) to verify from first principles:
     * `M_3` (5-element diamond) is modular and NOT distributive; Birkhoff map on `M_3` is injective but misses `{a, b}` (`|O(J(M_3))| = 8` vs `|M_3| = 5`); 4-element chain has `|O(C_4)| = 5` downsets!
     * `N_5` (5-element pentagon) fails modularity (`x ≤ z` yet `x ∨ (y ∧ z) ≠ (x ∨ y) ∧ z`).
     * Paw graph (triangle + pendant edge, 4 vertices) is non-bipartite yet has `ν = τ = 2`; odd cycles `C_3, C_5, C_7` have `ν = k < k + 1 = τ`.
     * LYM cross-multiplied integer bound `∑ |A|!(n - |A|)! ≤ n!` and Sperner `C(n, n/2)` sharpness for `n = 1..6`; finite Kleene chain bound `n - 1` sharp on `n`-element chain.
   - Inspect Lean theorem signatures across `OrderLatticeCombinatorics/` to confirm NON-VACUITY and genuine generality (NO size caps!): Knaster–Tarski (`Fix(F)` complete lattice + `fix_join_not_ambient`), Dedekind `N_5` & Birkhoff `M_3` iff characterizations, Birkhoff representation isomorphism + converse, Mirsky, Dilworth (Galvin induction), Erdős–Szekeres, LYM & Sperner, Gallai, König (from Dilworth), Hall + deficiency (from König), integer Birkhoff–von Neumann & 1-factorization, odd cycles for all `k ≥ 1`, and `check_sound`.

5. **Gate 5 (Negative Controls):**
   - Verify `NegativeControls.lean` (`9/9` false Lean claims genuinely refused by the Lean kernel!) and tampered-package refusals in Python.

6. **Gate 6 (`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/SOP27_WHY_PEEL_OPUS56_V41.md`:
   - Stage A->B bare-operator extraction (strip lattice/graph labels -> monotone fixed-point closure `Fix(F)`, finite forbidden-substructure obstructions `M_3/N_5/C_{2k+1}`, chain-antichain min-max duality `Dilworth -> König -> Hall -> BvN` as one unified discrete primal-dual backbone, and double-counting permutation/chain weights `LYM`).
   - Future-Back Inversion (from a unified discrete duality & obstruction-certificate architecture, what standard textbook/algorithmic separations look artificial?).
   - 5-Layer Recursive "Why?" peel down to certified algebraic/combinatorial bedrock (with explicit T1–T4 false-bedrock sieve check) — WHY does `Dilworth => König => Hall => BvN` collapse four famous min-max theorems into a single inductive chain-cover spine, WHY is `M_3/N_5` the exact minimal obstruction threshold (`|L| = 5`) while Birkhoff injectivity NEVER fails on finite bounded lattices (only surjectivity fails!), WHY does `paw graph` (`ν = τ = 2`) break the naive converse of König while `C_{2k+1}` proves bipartiteness cannot be dropped, and which bare-form operator transfers across our pillars PASS vs FAIL!

7. **Gate 7 (Teardown & Final Verdict):**
   - Delete `/tmp/audit_v41_sandbox` and `/tmp/audit_v41_zsc.py`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/AUDIT_FLASH_OPUS56_V41_VERDICT.md` with clear top-line `VERDICT: PASS` or `VERDICT: FAIL`, defect counts (`R1_critical`, `R2_major`, `R3_minor`), exact command receipts, SHA-256 digests, and ZSC results.
