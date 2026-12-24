ALETHEIA-SCOPE: pure-math

# Stage Consolidation Branch for `teorth/optimizationproblems` 1a (#1072 + #1133) & Clean Re-Cut of 90a + Conflict-Free Checks for #1135/#1136/#1137

## STRICT RULE (SOP-23 — 3rd-Party Repo Safety)
- Do **NOT** open any PR on `teorth/optimizationproblems`, do **NOT** post any comment on `teorth/optimizationproblems`, and do **NOT** push to already-open PR branches (`1a-bound-improvement`, `49a-bound-improvement`, `100a-bound-improvement`, `98a-bound-improvement`) yet!
- ONLY stage clean new branches on our fork `ahrazzle/optimizationproblems` (or local patches) AND verify `python3 -B scripts/check_pages.py` against current `teorth/optimizationproblems:main`, so PI can review & greenlight in one click!

## Tasks
1. Clone `https://github.com/teorth/optimizationproblems.git` (current `main`) into a temporary directory (clean up via `shutil.rmtree` at the end!).
2. **Task A — Consolidated `1a` branch (`ahrazzle/optimizationproblems:1a-consolidated-1072-1133`):**
   - Fetch `#1072` (`git fetch origin pull/1072/head:pr1072`) and `#1133` (`git fetch origin pull/1133/head:pr1133`), inspect BOTH diffs carefully and read `CONTRIBUTING.md`'s *"When a constant already has an open pull request"* section!
   - Cut a fresh branch `1a-consolidated-1072-1133` directly from current `origin/main`.
   - Apply BOTH `#1072` (`@dwgx`, `1.502664611739461674* [Kang2026-1a]`) AND `#1133` (`@ahrazzle`, `1.502664611731* [Arifuddin2026-1a]`) in chronological order (`#1072` first, then `#1133`) in `constants/1a.md`, `README.md`, `progress.md` (and any bibliography/refs), preserving EVERY contributor's exact reference key, wording, asterisk, date, and credit!
   - Run `python3 -B scripts/check_pages.py` and verify it matches `origin/main` cleanly with zero new issues.
   - Commit with `Author: Ahraz Arifuddin <shahid@askaconsult.com>` (zero vendor names, zero `Co-Authored-By`) and push ONLY to `ahrazzle/optimizationproblems:1a-consolidated-1072-1133` (non-force!).
   - Draft a crisp third-person PR body (`<=25` lines, referencing `#1072` and `#1133` cleanly, crediting `@dwgx` / Xue Kang first and noting `#1133` builds on `#1072`'s 524,288 heights, concise `"AI assisted..."` line) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1a_consolidated_pr/body.md`.
3. **Task B — Clean `90a` branch from current `main` (`ahrazzle/optimizationproblems:90a-bound-improvement-rebased`):**
   - Cut a fresh branch `90a-bound-improvement-rebased` directly from current `origin/main`, apply the exact `constants/90a.md`, `README.md`, `progress.md` changes from `ahrazzle/optimizationproblems:90a-bound-improvement` (`cf2e23fa776cb5dc07e380c939e4bbf90bcad3b0`, pinned to `Foundation-0/math0` @ `294c8ffe1aa0f28273e8b3b142148710b0cdf4ae`), verify `python3 -B scripts/check_pages.py`, commit cleanly, push ONLY to `ahrazzle/optimizationproblems:90a-bound-improvement-rebased`, and update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/body.md` line 22 (`This branch starts at <current main short sha>`).
4. **Task C — Dry-run merge check on `#1135` (`49a`), `#1136` (`100a`), `#1137` (`98a`):**
   - Check in the temporary clone whether ANY other open PRs contest `49a lower`, `100a upper`, or `98a lower` on `teorth/optimizationproblems`!
   - Report whether `#1135`, `#1136`, `#1137` are uncontested (just need a clean `git merge origin/main` on their existing fork branches) or whether any of them also have a contesting PR cluster!
5. Clean up the temporary clone and write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_consolidation_prep_receipt.txt`:
   - `STATUS=STAGED_PENDING_PI_APPROVAL`
   - `MAIN_SHA=<current teorth/optimizationproblems main sha>`
   - `PR1A_CONSOLIDATED_BRANCH=ahrazzle/optimizationproblems:1a-consolidated-1072-1133`
   - `PR1A_CONSOLIDATED_SHA=<sha>`
   - `PR1A_CHECK_PAGES=<PASS|FAIL>`
   - `PR90A_REBASED_BRANCH=ahrazzle/optimizationproblems:90a-bound-improvement-rebased`
   - `PR90A_REBASED_SHA=<sha>`
   - `PR90A_CHECK_PAGES=<PASS|FAIL>`
   - `CONTEST_CHECK_1135_49A=<UNCONTESTED|CONTESTED_BY_#...>`
   - `CONTEST_CHECK_1136_100A=<UNCONTESTED|CONTESTED_BY_#...>`
   - `CONTEST_CHECK_1137_98A=<UNCONTESTED|CONTESTED_BY_#...>`
   - `UPSTREAM_PR_OPENED=NO`
   - `CLEANUP_OK=YES`
