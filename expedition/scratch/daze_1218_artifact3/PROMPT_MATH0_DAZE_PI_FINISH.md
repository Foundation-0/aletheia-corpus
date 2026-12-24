# Task: Finish Kernel Check, `3× R4`, and Commit for `LPI-195` + `LPI-197` Pure-`Init` Lean 4 Package (`pr_math0_daze_pi_wall_lean`)

A prior worker already wrote and cleanly built (`lake build` zero warnings!) `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_daze_pi_wall_lean/repo/results/daze-correction-wall-sphere-wallis/` on current `origin/main` before hitting its wall-clock deadline while `leanchecker --fresh` was running.

## Steps (`<= 240s`!)
1. Inspect `results/daze-correction-wall-sphere-wallis/` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_daze_pi_wall_lean/repo`:
   - Confirm `lake build --wfail` (RC=0, 0 warnings, 0 `sorry`, 0 `axiom`, 0 `native_decide`, 0 `set_option` relaxations).
   - Run `lake env $HOME/.local/bin/leanchecker --fresh` on all modules (RC=0!).
   - Run `#print axioms` on EVERY main theorem across the package (record exact axiom sets; confirm zero custom axioms / `sorryAx`).
   - Run `3× R4` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) on `verify_daze_pi_wall.py` (confirm zero `float(`, zero bare `assert`, all 3 RC=0, identical stdout SHA-256).
   - Run hygiene grep: `rg -n "SOP-|LPI-|EXP-Q|KG-|CS-|AUDIT-|/home/" results/daze-correction-wall-sphere-wallis` (must exit 1!).
2. Ensure `.lake/` is gitignored (NOT tracked!) and commit cleanly on branch `feat/daze-correction-wall-sphere-wallis-lean` with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (ZERO `Co-Authored-By`). **Do NOT push or open a PR yet** — coordinator will run a blinded cross-family audit first!
3. Write a concise `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_1218_artifact3/RECEIPT_MATH0_DAZE_PI_LEAN.md` with branch, commit SHA, file/theorem counts, exact `#print axioms`, `leanchecker --fresh` RC, `3× R4` SHA-256, and `RG_EXIT=1`.
