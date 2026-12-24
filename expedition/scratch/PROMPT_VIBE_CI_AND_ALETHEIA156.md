Perform two quick, bounded engineering checks/fixes (~60-90s total):

TASK 1 — Check Palomar #8 Preflight CI (`Foundation-0/math0` run `49534385079`):
- Run `gh run view 49534385079 --repo Foundation-0/math0 --json status,conclusion,url` (single check, no polling loop!).
- If `conclusion == "success"`:
  - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/08_bala_supercongruence.md` status from `READY_TO_SUBMIT (PENDING_BLIND_AUDIT)` to `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)` and include the CI run URL `https://github.com/Foundation-0/math0/actions/runs/49534385079`.
  - Update row 8 in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/palomar-submissions/INDEX.md` to `READY_TO_SUBMIT (CI GREEN + PE-01..04 PASS)`.
- If still running/queued or failed, record the exact status/conclusion honestly (if failed, inspect the failed step log tail with `gh run view 49534385079 --repo Foundation-0/math0 --log-failed | tail -n 30` and report it!).

TASK 2 — Fix `Foundation-0/aletheia#156` `verify-r4-r5` CI lint failure (flagged by Kaizen Cycle 66):
- Inspect `gh pr checks 156 --repo Foundation-0/aletheia` and check why `verify-r4-r5` failed (Kaizen flagged `THEORY.md:86,121` unlabelled `227,540` and `AGENTS.md:12` / `SKILL.md:18,44` v1 `R1-R5`/`9 Gates` vs `10 gates, R1-R7`).
- Check the repo worktree / clone `Foundation-0/aletheia` branch `feat/sync-aletheia-research-plugin-dec15` in `/var/tmp/aletheia_pr156_lint` (and sync any needed fix cleanly to `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/` ONLY if `AGENTS.md` and `SKILL.md` stay strictly `< 24,000 B` and `agy plugin validate --strict` passes `RC=0`!).
- Also copy our newly added `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/references/PALOMAR_EDITORIAL_CHECKLIST.md` (`PE-01..04`) into `Foundation-0/aletheia#156` so the PR stays 100% in sync with live plugin!
- Re-run the exact `verify-r4-r5` check script locally to confirm `RC=0`, run `agy plugin validate --strict` (confirm `RC=0` and byte sizes of `AGENTS.md` and `SKILL.md` both `< 24,000 B`), run `aletheia audit-check`, commit cleanly, and push to `origin feat/sync-aletheia-research-plugin-dec15`!

Write a compact (`<= 14` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ci_and_aletheia156_receipt.txt`.
