# SOP-26 Option A Systemic Fix (`upstream_pr_preflight.py`) + Ledger Update (`LPI-194` & SOP-26)

Build, verify (`3x R4`), and live-test our permanent fail-closed pre-flight gate for upstream GitHub PRs, AND log `LPI-194` + SOP-26 cleanly across all ledgers.

## Step 1: Implement `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/upstream_pr_preflight.py`
Write a clean, zero-third-party-dependency Python 3 script (zero bare `assert`s, zero floats, `-I -B`, `-I -O -B`, `-I -B -W error` clean!) accepting:
- `--repo <owner/repo>` (required, e.g. `1337isnot1337/bsd-further`)
- `--base <branch>` (default `main`)
- `--repo-dir <path>` (optional local git checkout; if omitted, uses `--touched-file` list or `--pr <num>`)
- `--head-ref <branch>` (local branch to diff against `base`, e.g. `refactor/c15-small-polynomial-mass`)
- `--body-file <path>` (optional PR body file; automatically extracts ALL `Closes #N`, `Fixes #N`, `Resolves #N`, `#N` issue references!)
- `--issues <csv>` (optional explicit comma-separated issue numbers to verify `OPEN`)
- `--exclude-pr <num>` (optional PR number to ignore when checking open PR collisions against an already-opened PR)
- `--json` (optional machine-readable output)

Fail-closed checks performed live via `gh api` / `gh issue view` / `gh pr list` (read-only, NEVER modifies git working tree or `.lake/`!):
1. **Live Linked-Issue State Gate (`RC=2` if ANY closed!):** For every issue referenced by `Closes/Fixes/Resolves #N` in `--body-file` (or `--issues`), query `gh api repos/<repo>/issues/<N>` and FAIL CLOSED (`RC=2`) if `state != "open"`, printing `closed_at`, `state_reason`, and closing event/PR if available!
2. **Live Upstream Base Staleness & File-Overlap Gate (`RC=3` if stale collision!):** Query `gh api repos/<repo>/commits/<base>` live SHA. If `--repo-dir` + `--head-ref` provided, compute local `base_sha` (merge-base with local `main`/`origin/<base>`) and local touched files (`git diff --name-only <base_sha>..<head_ref>`). If live `origin/<base>` SHA != local `base_sha`, fetch the list of files changed upstream via `gh api repos/<repo>/compare/<base_sha>...<live_sha>` and FAIL CLOSED (`RC=3`) if ANY touched file was already modified/deleted on live `<base>`!
3. **Live Open & Recently-Merged PR Collision Gate (`RC=4` on file overlap!):** Query `gh pr list --repo <repo> --state open --limit 30 --json number,title,headRefName,files` (skipping `--exclude-pr`) and recently merged PRs since `base_sha`; FAIL CLOSED (`RC=4`) if any open/merged PR overlaps our touched files!
4. **PR Body Hygiene Gate (`RC=5` on leak!):** If `--body-file` provided, scan for `/home/`, `Co-Authored-By`, `LPI-\d+`, `EXP-Q`, `SOP-\d+`, `task-\d+` and FAIL CLOSED (`RC=5`) on any match!
5. Print a compact `<=12L` pass/fail receipt (with `PREFLIGHT_VERDICT=PASS` / `FAIL_CLOSED_ISSUE` / `FAIL_UPSTREAM_DRIFT` / `FAIL_PR_COLLISION` / `FAIL_BODY_HYGIENE`).

## Step 2: Verify (`3x R4` + Live Regression Test)
1. Run `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `--self-test` (include a clean `--self-test` verifying parser & regexes offline with zero network calls and identical stdout SHA-256 across all 3 runs!).
2. Run a LIVE non-destructive test against `1337isnot1337/bsd-further` with `--body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/PR1_BODY.md` and `--body-file .../PR2_BODY.md` to confirm it **FAILS CLOSED (`RC=2`)** catching closed Issues `#1` and `#2`!

## Step 3: Update Ledgers (`LPI-194` + SOP-26)
Update cleanly under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:
1. `cartography/PI_INBOX.jsonl`: append `LPI-194` (`2026-12-20T06:19:28Z`, `ACTIVE`): SOP-26 closed-issue oversight on `bsd-further` PRs `#22`/`#23` + apply `Foundation-0/verge` (checking open PRs/branches) to `1337isnot1337/bsd-further` and other relevant proof/Lean work.
2. `cartography/PI_IDEAS_LEDGER.md`: add `LPI-194` (`ALIVE`) + SOP-26 systemic fix record (`upstream_pr_preflight.py` Option A + Options B & C).
3. `cartography/EXPERIMENTATION_QUEUE.md`: add `EXP-Q-LPI194-VERGE-BSD` (`IN_PROGRESS`) and keep open `WIP <= 25` (close 1 already-completed row if needed so `WIP <= 25`!).
4. `cartography/KAIZEN_CHANGELOG.md`: append concise SOP-26 entry (`upstream_pr_preflight.py` fail-closed pre-PR freshness gate + 2 alternates).
5. `verification/AUDIT_LOG.md`: append SHA-256 preregistration for `LPI-194` + `upstream_pr_preflight.py` `3x R4` receipt.

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/verge_foundation0/RECEIPT_SOP26_PREFLIGHT_AND_LPI194.md`.
