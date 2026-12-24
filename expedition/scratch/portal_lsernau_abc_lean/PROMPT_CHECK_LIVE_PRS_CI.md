# Task: Quick CI & Review Status Check on Our 3 Live Math PRs

Run read-only `gh` commands (no writes to any repo!) to check the exact live status, CI check runs, CLA status, and any reviewer/bot comments on our 3 live PRs:
1. `lsernau/abc-lean#1`
2. `google-deepmind/formal-conjectures#10793`
3. `Foundation-0/math0#190`

Specifically check:
- `gh pr view <N> --repo <owner/repo> --json state,mergeable,statusCheckRollup,comments,reviews,latestReviews`
- If any CI job failed (especially on `formal-conjectures#10793`), inspect the failure summary (`gh pr checks` or failed run log tail `<=40L`) so we can immediately fix it!

Write a crisp `<=30L` summary to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LIVE_PRS_CI_STATUS.md`
with one concise bullet block per PR: state, CI checks (pass/pending/fail + exact error if fail), comments/CLA status.
