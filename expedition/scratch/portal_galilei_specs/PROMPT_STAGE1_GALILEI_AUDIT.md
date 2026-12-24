# Stage-1 Verification Strike (`GALILEI-1`): Spec-Alignment, Transitive-Axiom & Spec-Completeness Audit on `Foundation-0/math0#191`

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/REPORT_GALILEI_SPECS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/SUMMARY_GALILEI_SPECS.md`.

## Goal
Build and run a **zero-shared-code Stage-1 prototype auditor** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/spec_audit_stage1.py`, enforcing `R4` parity: `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s) closing the 3 concrete blind spots Galilei's *"Who Specs the Provers?"* exposed in our own verification stack, and **run its kill gate directly against our 5 freshly compiled `Foundation-0/math0#191` Lean 4.36.0 files**:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/AbcSharp70.lean`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/Erdos977OrderClass.lean`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/ManyTermsUnlocks.lean`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/BrownianGramDirichlet.lean`

## Three Concrete Audit Legs (With Exact Negative-Control Kill Gates!)
1. **Leg 1 — Transitive-Import Axiom & `sorry`/`opaque`/`partial`/`csimp` Closure Auditor:**
   - Parse every theorem/lemma declaration AND every `import` in all 5 files, trace the transitive import graph inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo` (specifically checking whether ANY upstream imported module in `lsernau/abc-lean` uses `axiom`, `sorry`, `opaque`, `partial`, `unsafe`, `implemented_by`, or `@[csimp]`!).
   - Compare static AST scan against actual `#print axioms` output (checking whether our 5 files accidentally transitively touch any `opaque`/`implemented_by`/`csimp` or if they are 100% pure kernel `[propext, Classical.choice, Quot.sound]`).
2. **Leg 2 — Docstring / Spec-to-Formal Alignment & Hypothesis Non-Vacuity Check:**
   - For every headline theorem in all 5 files (`universal_curvature_rigidity`, `haar_entropy_energy`, `height_rigidity`, `dirichlet_bessel`, `tripod_gram_not_psd`, `abc_explicit`, `fermat_last_theorem_sharp`, `erdos_977`, `eq_G`, `four_uniform`, `factorial_three_high`, `dirichlet_energy`), extract the exact formal Lean type signature + docstring/comment claim, check for:
     * hidden `False`/vacuous preconditions, unused hypotheses, silently weakened quantifiers (e.g. `∃` instead of `∀`, `≤` instead of `<`, `Nat` truncation traps like `a - b = 0`), or unstated `noncomputable`/coercion pitfalls!
   - Include **>= 3 synthetic negative controls** (planted vacuous hypothesis, planted `Nat` subtraction bug, planted hidden `axiom` / `csimp`) proving the auditor catches 100% of planted defects!
3. **Leg 3 — `--spec-completeness` Mutation Check (Kill Gate on `AbcSharp70.lean` & `UniversalCurvatureRigidity.lean`):**
   - Run 2–3 targeted Lean statement-perturbation checks in `/tmp/galilei_mut_check/` using `flock /tmp/aletheia_lean_abc.lock lake env lean`:
     * e.g., flip the inequality sign or tighten the constant slightly in a standalone copy of a headline theorem (`AbcSharp70` surplus/bound or `UniversalCurvatureRigidity` `-3` $\to$ `0` or tightening `dirichlet_bessel` RHS `H(Z)` $\to$ `H(Z) - 1`) and verify the existing proof **REJECTS with non-zero exit code for the right type-mismatch reason** (proving the statement is genuinely load-bearing and not vacuously proved by `simp`/contradiction!).

## Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/spec_audit_stage1.py` (tested under `-I -B`, `-I -O -B`, `-I -B -W error`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/STAGE1_GALILEI_VERDICT.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_galilei_specs/SUMMARY_GALILEI_STAGE1.md` (**strictly `<=30 lines`**: transitive upstream `abc-lean` scan result, docstring/spec alignment verdict on all 5 `math0#191` files, planted-defect recall, mutation-oracle verdicts, and whether any real spec defect was found!).
