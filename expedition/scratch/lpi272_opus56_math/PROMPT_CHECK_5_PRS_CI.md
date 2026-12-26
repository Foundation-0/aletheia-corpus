Check GitHub PR state, review status, and GitHub Actions CI checks for these 5 open PRs in our Foundation-0 org:
1. `Foundation-0/verge#32`
2. `Foundation-0/incentre-lattices#137`
3. `Foundation-0/continuum#95`
4. `Foundation-0/math0#302`
5. `Foundation-0/math0#303`

Run `gh pr view <num> --repo <owner/repo> --json state,mergeStateStatus,statusCheckRollup` for each one. If any check FAILED, inspect the failing job log (`gh run view <run_id> --repo <owner/repo> --log-failed | tail -n 30`) so we know the exact error!
Write a crisp `<= 25` line summary table to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/PR_CI_STATUS.md` (zero em/en dashes).
