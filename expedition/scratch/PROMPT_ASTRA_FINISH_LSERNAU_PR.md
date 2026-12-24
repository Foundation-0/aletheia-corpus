Finish the in-place sharpened ABC PR branch `feat/sharpen-explicit-abc-constant` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/abc_lean_pr_stage` FAST (<= 180 seconds!).

Context:
- Your already-verified `Astra/*.lean` files are at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Astra/` (they already passed Lean 4.36.0 + `leanchecker` RC=0!).
- 5 files in `abc_lean_pr_stage` already have partial edits (`git status -sb`).
- Inspect `git diff` in `abc_lean_pr_stage`, cleanly complete the remaining edits (`Gluing/{Defs,GluedSystem,Pullback}`, `AuxiliaryPolynomial`, `SlopeOne`, `Rational`, `Theorems/Abc.lean`, `Theorems/AbcNumberField.lean`, `Theorems/Fermat.lean`, `Theorems/Bridge/FermatEquation.lean` — NOTE: avoid `norm_num` evaluating `2^(2^84)` directly which panics `Nat.pow`; use `rw [show 23 * 0 / 2 + 84 = 84 by norm_num]`!).
- Run `lake build Theorems.Abc Theorems.Fermat Theorems.AbcNumberField Statements` (verify `RC=0`, `0` sorry, zero broken callers!).
- Commit everything cleanly on `feat/sharpen-explicit-abc-constant` (`git commit -m "Sharpen explicit rational ABC constant to exp(2^(2^(23n/2 + 84))) and FLT threshold to 2^(2^84) + 6"`).
- Write `<=20L` receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LSERNAU_PR_READY.md` with commit SHA, `git diff --stat`, and `lake build` result.
