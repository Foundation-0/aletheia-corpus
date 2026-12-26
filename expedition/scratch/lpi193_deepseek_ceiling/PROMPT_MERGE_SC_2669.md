# Non-Force Merge `origin/main` into `feat/sharpen-steinke-zakynthinou-cmi-constant` (`#2669`)

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/rebase_sc_2669/repo`.
Because force-push is forbidden, convert the rebased branch back to a clean **fast-forwardable merge commit** on top of `fork/feat/sharpen-steinke-zakynthinou-cmi-constant`:
1. `git checkout feat/sharpen-steinke-zakynthinou-cmi-constant`
2. `git reset --hard fork/feat/sharpen-steinke-zakynthinou-cmi-constant` (verify HEAD is `90cf09f7ed5f2c1a3581b9b797f8cc100936cef3`)
3. `git fetch origin main`
4. `git merge origin/main --no-edit` (if `HISTORY.md` conflicts, resolve cleanly by keeping ALL entries from both sides, preserving our chronological Steinke–Zakynthinou entry alongside upstream's new entries; verify ZERO Lean proof file changes relative to `90cf09f7ed5f2c1a3581b9b797f8cc100936cef3`!).
5. Complete the merge commit with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` and message `"Merge origin/main into feat/sharpen-steinke-zakynthinou-cmi-constant"` (NO `Co-Authored-By`, NO internal IDs).
6. Verify: `git status` clean, `git diff --check` RC=0, `git merge-base --is-ancestor fork/feat/sharpen-steinke-zakynthinou-cmi-constant HEAD` RC=0 (strictly non-force fast-forward pushable!), and `git diff --stat origin/main..HEAD` shows the exact 18 files (`12` proof/result files + `6` catalog files). Do NOT push.

Write `<=15L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi193_deepseek_ceiling/RECEIPT_MERGE_SC_2669.md`.
