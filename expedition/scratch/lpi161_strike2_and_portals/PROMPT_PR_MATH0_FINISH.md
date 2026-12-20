Finish opening the `Foundation-0/math0` PR from the already-staged worktree `/tmp/wt_math0_tropical_erdos311` (branch `feat/tropical-farkas-z5-and-erdos311-crossing`).

DO NOT delete `/tmp/wt_math0_tropical_erdos311` before committing/pushing, and DO NOT commit any `.lake/` directory or build artifacts!
Steps (complete in <= 180s):
1. Inspect `git -C /tmp/wt_math0_tropical_erdos311 status -s` and read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for PR/README prose.
2. Check if the Lean modules in `studies/erdos-open-progress/erdos-311/lean/` and `studies/tropical-farkas-z5/` already built cleanly in `.lake/` — run `lake build` + `$HOME/.local/bin/leanchecker --fresh` (with a 90s cap per module; verify 0 `sorry`/`admit`/custom `axiom`s).
3. Run BOTH Python scripts (`verify_erdos311_branch_crossing.py` and the `tropical-farkas-z5` verifier) under full `3x R4` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify 0 bare `assert`s.
4. Check `rg` across all staged/new files (excluding `.lake/`) for ZERO matches of `LPI-|SOP-|CS-|FB-|EXP-|Track S|AUDIT-|[REDACTED_SECRET:unix_home_path]|codex|astra|mistral|vibe|gemini|claude`.
5. Stage ONLY source files (`README.md`, `.py`, `.lean`, `lakefile.toml` — NEVER `.lake/`!), verify `git status` is clean of `.lake/`, commit cleanly, `git push -u origin feat/tropical-farkas-z5-and-erdos311-crossing`, and open the PR via `gh pr create --repo Foundation-0/math0` (apros prose, honest scope attributing prior `#185` bound for Erdős #311 without claiming an improved upper bound).
6. Remove the worktree (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 worktree remove --force /tmp/wt_math0_tropical_erdos311`).
7. Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/PR_RECEIPT_MATH0.md` with PR URL, commit SHA, file paths, 3x R4 & Lean receipts.
