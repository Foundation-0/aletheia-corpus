# STRIKE 3 (LPI-152): Formalize & Compile `sparse_overlap`, `four_uniform`, & `factorial_three_high` in Lean 4

## Context & Existing Files
- Working repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`
- Reference derivations & pilots:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/s1_extracted_notes.txt` (around line 493 — live `sparse_overlap` pilot!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S1_MISSING15_ENGINE_ASTRA.md` (`sparse_overlap`, `erdos_szemeredi_three_sets`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S3_DERIVED_SYZYGY_ASTRA.md` (`four_uniform`, `factorial_three_high`, `many_uniform`)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/DEEP_GENERATIVE_PEEL_LPI149/S6_FIVE_PATH_CONVERGENCE_BRAID.md` (joint-support inequality and gap for `AbcManyTerms`)

## Objective
1. Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/ManyTermsUnlocks.lean` containing THREE clean, axiom-verified Lean 4 theorems (ZERO `sorry`, `#print axioms` = `[propext, Classical.choice, Quot.sound]`):
   - **`sparse_overlap`** (from `erdos_szemeredi_three_sets` — reproduce and polish S1's verified Lean pilot cleanly!).
   - **`four_uniform`**: finiteness / height-bound theorem for `x_0^k + x_1^k + x_2^k = x_3^k` (coprime, no vanishing proper subsum) for `k = 7` and all `k >= 9` (note: explicitly respect S6's finding that `k = 8` is excluded by the `AbcManyTerms` threshold!), via `AbcManyTerms` (both as a clean standalone conditional theorem on `AbcManyTerms` AND instantiated unconditionally against `repo/`'s `Theorems.abc_many_terms` if the signature aligns!).
   - **`factorial_three_high`**: finiteness / explicit bound for `1 + a! + b! = y^k` via `AbcManyTerms` / joint-support gap (Law-4 honest: if `repo/`'s `abc_many_terms` has a specific constant or hypothesis, state the exact bridge cleanly with zero smuggling!).
2. **CRITICAL LEAN SERIALIZATION (`K-06`):** Always run Lean checks via:
   `flock /tmp/aletheia_lean_abc.lock lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/ManyTermsUnlocks.lean`
   from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/`. NEVER run full `lake build`.
3. Verify `#print axioms` for every theorem in `ManyTermsUnlocks.lean`.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/STRIKES_LPI152/STRIKE3_SUMMARY.md` (STRICTLY <= 30 lines: exact theorems compiled, conditional vs unconditional status, `#print axioms`, ready-for-`math0` PR notes).
