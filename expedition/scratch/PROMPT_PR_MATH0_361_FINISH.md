# Task: Fast 3-Minute Finish — `Foundation-0/math0` Erdős #361 PR (`vibe/mistral-5-0-flash`)

**MANDATORY:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` before finalizing `README.md` or the PR body!

A prior worker ALREADY created worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361` (branch `feat/erdos-361-involution-reduction`) and wrote `studies/erdos-open-progress/...` before hitting its 600s deadline.

## Fast Steps (<3 min!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361/studies/erdos-open-progress/` (check `Erdos361Involution.lean`, `verify_erdos361_wall.py`, `verify_q3_and_neighbors.py`, `README.md`, `.gitignore`).
2. Finish any remaining Lean compile error in `Erdos361Involution.lean` (pure-`Init` Lean 4.36.0 — 0 `sorry`, 0 `admit`, 0 `native_decide`, 0 warnings, `[propext, Classical.choice, Quot.sound]` only) and run `lake build` + `$HOME/.local/bin/leanchecker --fresh` under `host_resource_guard.py --pool lean --min-mem-gib 8` -> RC=0!
3. Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_erdos361_wall.py` and `verify_q3_and_neighbors.py` -> RC=0, identical SHA-256, 0 bare asserts, 0 `__pycache__`!
4. Verify `README.md` follows `apros` voice and leak scan is 100% CLEAN (ZERO `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `SOP-`, `CS-`, `W2-`, `EXP-`, `AUDIT-`, `Track S`, `KG-`, secrets, `.lake/`, `__pycache__`).
5. Commit cleanly (do NOT track `.lake/`), push `feat/erdos-361-involution-reduction` to `origin`, open the PR on `Foundation-0/math0` via `gh pr create` with clean `apros` title & body, remove `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361` via `git worktree remove --force`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_361_RECEIPT.md` (`<=25` lines) with PR URL, commit SHA, all receipts, and clean-scan confirmation!
