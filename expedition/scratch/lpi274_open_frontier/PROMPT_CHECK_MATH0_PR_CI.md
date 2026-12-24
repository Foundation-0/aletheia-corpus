Check the current GitHub Actions CI and mergeability status for our 5 open Foundation-0 PRs:
1. `Foundation-0/math0#302`
2. `Foundation-0/math0#303`
3. `Foundation-0/verge#32`
4. `Foundation-0/incentre-lattices#137`
5. `Foundation-0/continuum#95`

Use `gh pr view <num> --repo <owner/repo> --json number,state,mergeable,mergeStateStatus,statusCheckRollup,headRefName` for each.
Write a crisp `<=20`-line markdown summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/PR_CI_STATUS_LATEST.md` with one table row per PR showing: PR, branch, state, mergeStateStatus, passed/total checks, and any failed/pending check names.
