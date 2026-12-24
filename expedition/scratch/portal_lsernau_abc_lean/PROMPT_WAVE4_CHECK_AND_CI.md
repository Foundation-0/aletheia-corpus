# Task: Quick `leanchecker` on Wave-4 Erdős Modules + Live CI Check on PRs #10794, #59229, #190

1. **Kernel-verify the 4 Wave-4 Erdős `.olean` modules with `leanchecker` (`v4.36.0`)**:
   Check where the Wave-4 `.olean`s live (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/.lake/build/lib/lean/` or `astra_unlocks/`).
   Export `LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"` and include `$LEAN_SYSROOT/lib/lean` in `LEAN_PATH` along with `repo/.lake/build/lib/lean` + mathlib/batteries/etc. (check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LEANCHECKER_V436_RECEIPT.md` lines 1-25 for the exact working `LEAN_PATH` invocation!).
   Run `leanchecker` on `Erdos367FromAbc`, `Erdos935FromAbc`, `Erdos393FromAbc`, and `Erdos364FromAbc` (plus `Wave4ABC`, `Wave4Block`, `Wave4Factorial` if built). Record exact exit codes!
2. **Check live CI status** (read-only `gh pr view`) on:
   - `google-deepmind/formal-conjectures#10794`
   - `facebookresearch/atlas-lean#59229`
   - `Foundation-0/math0#190`
   - `lsernau/abc-lean#1`
   Note any CI failures or reviewer/bot comments!
3. Write a concise `<=30L` report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/WAVE4_LEANCHECKER_AND_CI.md`
