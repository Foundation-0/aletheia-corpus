Audit how far behind the GitHub repository `Foundation-0/aletheia` is compared to our live Aletheia plugin at `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/`.

### Exact Tasks (Read-Only Audit + Write Concise Report)
1. Use `gh` to check `Foundation-0/aletheia`:
   - Latest 5 commits on `main` (SHA, date, subject).
   - ALL open PRs on `Foundation-0/aletheia` (number, title, head branch, updated date, CI/review status).
   - Non-`main` remote branches updated recently.
2. Inspect the repo structure of `Foundation-0/aletheia` (via `gh api` or a shallow clone in `/var/tmp/aletheia_audit_ro/`, deleting `/var/tmp/aletheia_audit_ro/` afterwards) and compare against `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/`:
   - List every file/capability present in our live plugin (`rules/AGENTS.md`, `skills/aletheia-research/SKILL.md`, `references/`, `scripts/`, `hooks/`, `hooks.json`, `data/`, `profiles/`) that is missing or stale in `Foundation-0/aletheia` `main` AND open PRs (e.g., `SOP-28`/`K-12`, `K-11b` `portal_repo_excavate.py`, `K-13` `repo_rate_limit_guard.py`, `select_pareto_model.py`, `ext_worker_run.py`, `epistemic_health_check.py`, `KAIZEN_HEURISTICS_C65_DEC15.md`, `hooks/`, etc.).
   - Check whether any open PRs on `Foundation-0/aletheia` already carry part of this diff and are just waiting for review/fix/merge, or whether a fresh consolidated sync PR is needed.
3. Write a concise, exact report (<=40 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ALETHEIA_REPO_DELTA_DEC15.md` and also to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_aletheia_audit_receipt.txt`.
4. Do NOT modify `Foundation-0/aletheia` or any plugin files yet — report-only! Clean up `/var/tmp/aletheia_audit_ro/` before exiting.
