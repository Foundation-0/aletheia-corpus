# Task: Live Delta #4 Pull (`continuum#102` `CLOCK_WALL.md`, `#104`, `#103` Commit #6 CI) + `Foundation-0/aletheia` Stacked PR Base Check

You are a lightweight CPU/network-only fetch worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`). Do NOT run GPU workloads, do NOT run `lake`/`lean`, do NOT clone repos (use `gh api` / `gh pr view` only!), and do NOT post comments or push commits.

## Part A: `Foundation-0/continuum` Delta #4 (Baseline: `#102` @ `89289def`, `#104` @ `c0f35dab`, `#103` @ `758d91d1`)
1. Fetch ALL new commits, exact patches, FULL raw text of new/updated files (`CLOCK_WALL.md`, `verify_clock_wall.py`, updated `ROTATION.md`, `THEOREM.md`, etc.), and ALL new comments since `10:13Z` on:
   - `Foundation-0/continuum#102` (commits `4af10d45`, `3074709f`, and anything newer; comments at `10:30Z`, `10:35Z`, and anything newer!).
   - `Foundation-0/continuum#104` (any new commits or comments after our comment `8183119255`!).
   - `Foundation-0/continuum#103` (CI check status on Commit #6 `758d91d1` + any new peer comments!).
   - Check `gh pr list --repo Foundation-0/continuum --state open --limit 10` for any `#105+`.
2. Save ALL full raw files, commit diffs, and verbatim comments under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/delta4/`.
3. Verify zero path collisions across all open continuum PRs (`#101`–`#104`+).

## Part B: `Foundation-0/aletheia` Stacked PR Base Inspection (`#171`, `#172`, `#174`)
1. Query `gh pr list --repo Foundation-0/aletheia --state open --json number,title,headRefName,baseRefName,headRefOid,mergeable,isDraft` and inspect the file lists + diff stats of `#171`, `#172`, `#174` (and any other claims-lock PR).
2. Using read-only `git` commands in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine` (NEVER modify anything there!) + `gh api` file fetches for `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_claims_lock_r5.py` on `#171`, `#172`, `#174`: determine which open PR branch matches our local `publish/` working tree most closely (i.e., where our 6 `I3` files produce a pure, minimal `I3`-only stacked diff!). Save comparison to `delta4/aletheia_base_check.md`.

## Required Output Report
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/DELTA4_CLOCKWALL_AND_ALETHEIA_REPORT.md` starting with:
`# VERDICT: DELTA4_CAPTURED`
Include:
1. Exact live HEAD SHAs and commit summaries on `#102`, `#104`, `#103` (+ Commit #6 CI status).
2. Verbatim summary of `orda-aska`'s new comments (`10:30Z`, `10:35Z`, and any newer) plus exact summary of `CLOCK_WALL.md` (especially §5 second-order action, ghost-freedom proof, 5D two-equal-spins exact result, and negative-flux claim) and `verify_clock_wall.py`.
3. Path-collision status (`#101`–`#104`+).
4. Exact `Foundation-0/aletheia` open PR stack (`#171`/`#172`/`#174`) and which exact base branch gives a clean `I3`-only stacked PR diff!
