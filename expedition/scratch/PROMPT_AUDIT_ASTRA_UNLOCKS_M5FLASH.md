You are executing Wave 3D (Mistral-5 Flash PRIMARY — Independent Adversarial Law-3 Audit & Synthesis) on all deliverables produced by GPT-6.3-Astra in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/`.

CRITICAL CONSTRAINT:
- Do NOT run `lake` or `lean` against `repo/` right now (our local `--pool lean` build `task-62807` is finishing its final ~29 modules + `leanchecker --fresh`). Focus 100% on fast, rigorous static/mathematical audit & report synthesis!

Inputs to inspect thoroughly:
1. ALL files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/` (`Erdos936FromAbc.lean`, `Erdos936Unconditional.lean`, `Erdos977FromAbc.lean`, `FCBridge.lean`, `SeedCatalytic.lean`, `PQ07TightMoves.lean`, `build_sharp.py`, `Astra/*`, `sharp_inputs/*`, `.check/*`).
2. The tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/abc_lean_astra_unlocks.log` (the final assistant analysis that was cut off at timeout — recover Astra's exact conclusions on all 3 missions!).
3. Compare `Erdos936FromAbc.lean` & `Erdos977FromAbc.lean` verbatim against the cached official `google-deepmind/formal-conjectures` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_wave_lpi145_147/fc_statements/{936,977}.lean`!

Tasks (strict Laws 2, 3, 4, 5 — adversarial zero-trust audit!):
1. **Static Zero-Trust Audit of Every Astra Lean File:**
   - Check EVERY `.lean` file in `astra_unlocks/` (including `Astra/*`) for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial def`, vacuous hypotheses, or definition drift!
   - Check **Exact Signature Match vs `formal-conjectures` (`936.lean` & `977.lean`):** Does `Erdos936FromAbc.lean` match ALL FOUR statements in `fc_statements/936.lean` (and `977.lean`) verbatim, or is there any tiny adapter/naming difference we should fix before compiling?
2. **Audit the Sharpened Explicit ABC Constant (`exp(2^(2^(⌊23n/2⌋ + 84)))` vs `exp(2^(2^(12n + 89)))`):**
   - Inspect `build_sharp.py`, `Astra/*`, `sharp_inputs/*`, and `.check/*`:
     * EXACTLY what changed in `lsernau/abc-lean` to reduce `12n + 89` → `⌊23n/2⌋ + 84`?
     * Did Astra ALREADY run Lean on it inside `.check/` (isolated copy)? Inspect any logs/receipts in `.check/`!
     * Is there ANY subtle cheating, weakened hypothesis, or extra axiom, OR is it a 100% genuine, valid tightening of `Theorems.abc_explicit`?
     * What did Astra conclude about the deeper double-exponential barrier (`2^35` in `InVanishingRange` & `j=2900`): can we push further (e.g. single exponential) or is there a genuine mathematical obstruction?
3. **Audit the `Seed` × `PQ-07` Catalytic Strassen Bridge (`SeedCatalytic.lean` & `PQ07TightMoves.lean`):**
   - Inspect both files verbatim! What exact mathematical theorem did Astra formalize linking `lsernau/abc-lean`'s `New.Seed` `Functional` to our `Foundation-0/math0` `PQ-07` Finite-Profile Catalytic Strassen Converse?
   - Check for zero Law-5 smuggling: is this an exact structural theorem (e.g., showing `Seed`'s `Functional` satisfies tight/catalytic Strassen laws or transfers a new theorem into `math0`)?
4. **Produce Exact Local Compilation & `leanchecker` Verification Script:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/verify_all_astra_unlocks.sh` (do NOT run it yet!) so the coordinator can run ONE serialized `--pool lean` command right after `task-62807` finishes to independently compile, `#print axioms`, and `leanchecker --fresh` EVERY SINGLE Astra Lean theorem (`Erdos936FromAbc`, `Erdos936Unconditional`, `Erdos977FromAbc`, `SeedCatalytic`, `PQ07TightMoves`, and the sharpened `⌊23n/2⌋ + 84` ABC constant)!

Deliverables:
- Full audit report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ASTRA_FRONTIER_UNLOCK_REPORT.md`
- Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ASTRA_UNLOCKS_AUDIT_SUMMARY.md`
- Verification script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/verify_all_astra_unlocks.sh`
