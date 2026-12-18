ALETHEIA-SCOPE: pure-math

# Task: Post PI-Approved `1a` Consolidated & `90a` PRs to `teorth/optimizationproblems` + Stage Consolidated Fork Branches for `49a`, `100a`, `98a`

You are executing TWO explicitly approved parts on `teorth/optimizationproblems` (upstream) and `ahrazzle/optimizationproblems` (fork):
- **PART A (POST LIVE UPSTREAM PRs — PI EXPLICITLY APPROVED):** Post the consolidated `1a` PR (`#1072` + `#1133`) and the uncontested `90a <= 13081*` PR to `teorth/optimizationproblems`, plus a brief pointer comment on `#1133`.
- **PART B (STAGE ON FORK ONLY — DO NOT OPEN UPSTREAM PRs YET!):** Stage consolidated branches on `ahrazzle/optimizationproblems` for the other 3 contested clusters (`49a`, `100a`, `98a`) with verified `scripts/check_pages.py` parity and draft PR bodies ready for user sign-off.

## Mandatory Hygiene & Style Rules
- **Author for our own commits:** `Ahraz Arifuddin <shahid@askaconsult.com>`. Never add `Co-Authored-By`, model names, CLI names, or vendor names anywhere.
- **Preserving other contributors:** For every other contributor's PR included in a consolidation, preserve their exact commit authorship (`git cherry-pick` or exact `--author` + original date), exact row text, reference key, links, date, asterisk, and AI-use disclosure.
- **No force pushes.** Never run `git push --force` or `--force-with-lease`. If a branch needs re-cutting onto a newer `upstream/main`, create a fresh branch name (e.g., `-v2`).
- **PR body style rules (STRICT for `teorth/optimizationproblems`):**
  1. Third-person scientific prose ONLY — **ZERO first-person `"I"` / `"my"` / `"we"`**.
  2. Past tense for completed automated verification checks (e.g., `"found zero violations and rejected ... negative controls"`).
  3. Refer to AI assistance strictly as `"AI"` (never model or vendor names).
  4. **NO** `"The asterisk stays..."` sentences and **NO** trailing `"Human review of the argument..."` sentences.
  5. **ZERO** internal tracking IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`), **ZERO** host paths (`[REDACTED_SECRET:unix_home_path]`), **ZERO** vendor/CLI names.
- **Zero bytecode:** Always run `PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_pages.py` (never leave `__pycache__`).

## Step 0: Inspect Existing Receipts & Local Repo
1. Read:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_consolidation_prep_receipt.txt`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_1133_comment_7835866346.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1a_consolidated_pr/body.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/body.md`
2. Locate the local clone of `optimizationproblems` referenced in `teorth_consolidation_prep_receipt.txt` (or clone freshly into `/tmp/teorth_opt_stage` if absent) and read `CONTRIBUTING.md`.
3. Fetch latest `upstream` (`https://github.com/teorth/optimizationproblems.git`) and `origin` (`https://github.com/ahrazzle/optimizationproblems.git`). Record current `UPSTREAM_MAIN_SHA = git rev-parse upstream/main`.
4. Query ALL currently open PRs on `teorth/optimizationproblems` via `gh api --paginate "repos/teorth/optimizationproblems/pulls?state=open&per_page=100"` and check which open PRs touch `constants/1a.md`, `constants/90a.md`, `constants/49a.md`, `constants/100a.md`, or `constants/98a.md`.
5. Run baseline `PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_pages.py` on `upstream/main` and save its output to `/tmp/check_pages_main.txt`.

## PART A: Post PI-Approved `1a` Consolidated PR & `90a` PR

### A1. Consolidated `1a` PR (`#1072` + `#1133`)
1. Confirm open PRs touching `constants/1a.md` are still strictly `#1072` and `#1133` (if a brand-new third open PR appeared on `1a`, STOP and report without posting; do not drop anyone's PR).
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1a_consolidated_pr/body.md` against all 5 PR body style rules above; polish any violation in place (while keeping full technical accuracy and credit to `#1072` / `@dwgx` and `#1133`).
3. Verify whether `origin/1a-consolidated-1072-1133` merges cleanly with zero conflicts onto current `upstream/main`:
   - Test with `git merge-tree --write-tree upstream/main origin/1a-consolidated-1072-1133` (or local trial checkout/rebase).
   - If `upstream/main` is still `49382f8b36ad451c5b5253691f4d83c657cfd5d6` OR merges with zero conflicts and `check_pages.py` matches `upstream/main`, use `ahrazzle:1a-consolidated-1072-1133`.
   - If `upstream/main` moved and causes any conflict (e.g. `README.md`), cut a fresh branch `1a-consolidated-1072-1133-v2` from latest `upstream/main`, cleanly replay `#1072` (preserving Xue Kang's exact commit author/date/row/credit) then `#1133` (preserving Ahraz Arifuddin's commit), verify `check_pages.py` matches `/tmp/check_pages_main.txt` with 0 new errors/warnings, and push non-force to `origin`.
4. Open the upstream PR:
   `gh pr create --repo teorth/optimizationproblems --base main --head ahrazzle:<1a_branch> --title "1a: Consolidate #1072 and #1133 upper bounds (1.502664611731*)" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_1a_consolidated_pr/body.md`
   Record `PR_1A_URL` and PR number.
5. Post a concise, polite, third-person pointer comment on `teorth/optimizationproblems#1133`:
   - State that consolidated PR `#<PR_1A_NUM>` has been opened from current `main`, combining `#1072` (with original commit authorship and attribution preserved) and `#1133` in chronological order, and that `#1133` can be closed once `#<PR_1A_NUM>` is reviewed/merged. (Do NOT close `#1133` automatically unless `CONTRIBUTING.md` explicitly directs contributors to close superseded PRs immediately.)
   - Record `PR_1133_COMMENT_URL`.

### A2. Uncontested `90a <= 13081*` PR
1. Confirm `constants/90a.md` is STILL uncontested among all currently open PRs on `teorth/optimizationproblems` (if an unexpected open PR now touches `90a`, do NOT post blindly — instead stage a consolidated branch on fork and record it in the receipt!).
2. Check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/body.md` against all 5 PR body style rules above (including verifying commit hash `294c8ffe1aa0f28273e8b3b142148710b0cdf4ae` on `Foundation-0/math0#179`, past tense for completed checks, zero `"I"`, zero vendor names, zero `"The asterisk stays..."` / `"Human review..."`). Polish if needed.
3. Verify `origin/90a-bound-improvement-rebased` merges cleanly with zero conflicts onto current `upstream/main` (if `upstream/main` moved and causes any conflict, cut `90a-bound-improvement-rebased-v2` from latest `upstream/main`, apply the exact `constants/90a.md` + `README.md` diff, verify `check_pages.py` matches `/tmp/check_pages_main.txt`, and push non-force to `origin`).
4. Open the upstream PR:
   `gh pr create --repo teorth/optimizationproblems --base main --head ahrazzle:<90a_branch> --title "90a: Improve upper bound to <= 13081*" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_90a_pr/body.md`
   Record `PR_90A_URL`.

## PART B: Stage Consolidated Fork Branches for `49a`, `100a`, `98a` (FORK ONLY — DO NOT OPEN UPSTREAM PRs!)

For each of the 3 contested clusters discovered from live open PRs (expected:
- **`49a`**: `#1093`, `#1127`, `#1135` -> branch `49a-consolidated-1093-1127-1135`, body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_49a_consolidated_pr/body.md`
- **`100a`**: `#1041`, `#1136` -> branch `100a-consolidated-1041-1136`, body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_100a_consolidated_pr/body.md`
- **`98a`**: `#1074`, `#1116`, `#1119`, `#1137` -> branch `98a-consolidated-1074-1116-1119-1137`, body `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_98a_consolidated_pr/body.md`
— adjust branch names and include any additional live open PR touching that constant file if one exists!):

For EACH cluster:
1. Fetch every PR ref (`git fetch upstream pull/<N>/head:refs/remotes/upstream/pr-<N>`), inspect its commit(s), author name/email/date, exact file diff, and PR description/AI disclosure/comments.
2. Cut a fresh branch directly from latest `upstream/main`.
3. Inspect `constants/<id>.md` on `upstream/main` to match exact table syntax, formatting, section headers, reference style, and ordering rules in `CONTRIBUTING.md`.
4. Apply the cluster's PRs in **chronological order** (matching the exact pattern requested in `teorth`'s `#1133` comment `7835866346` and used in `#1072+#1133`):
   - Preserve EVERY contributor's exact git authorship (`git cherry-pick` or `GIT_AUTHOR_NAME`/`GIT_AUTHOR_EMAIL`/`GIT_AUTHOR_DATE` matching their PR commit) and commit attribution.
   - Preserve EVERY contributor's exact row(s), bound, reference key, link, date, asterisk, and wording unchanged — do NOT drop, rewrite, or silently edit anyone else's row!
   - Check carefully whether any PR in the cluster touches files besides `constants/<id>.md` and `README.md` (e.g., `references.md`, images, data files) and preserve those cleanly too!
   - Ensure ONLY that constant's cell in `README.md` is updated to the tightest bound across the cluster (and check whether the tightest bound carries `*` in `constants/<id>.md` — preserve the exact `README.md` notation convention used by `upstream/main`).
   - Double-check if any PR in the cluster has a weaker bound than an earlier PR, a duplicate reference key, or a broken syntax edge case; resolve strictly according to `CONTRIBUTING.md` and document any nuance clearly in the draft PR body AND receipt.
5. Run `PYTHONDONTWRITEBYTECODE=1 python3 -B scripts/check_pages.py` on the staged branch and diff against `/tmp/check_pages_main.txt`. Require **0 new errors/warnings**.
6. Push ONLY to `origin` (`ahrazzle/optimizationproblems`) — non-force! **NEVER run `gh pr create` for `49a`, `100a`, or `98a`!**
7. Write a clean, ready-to-review draft PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_<id>_consolidated_pr/body.md` following ALL 5 PR body style rules above:
   - Concise summary of the consolidated cluster (listing each PR `#`, contributor `@handle`, bound, and chronological order).
   - Clear statement that every contributor's exact commit authorship, row, reference key, and attribution is preserved unchanged, and `README.md` reflects the tightest bound in the cluster.
   - Brief verification note (`scripts/check_pages.py` passed with no new warnings or errors against `main`).
   - Concise AI-use disclosure covering our PR's contribution (third-person, `"AI"`, no vendor/model names, no `"The asterisk stays..."` or `"Human review..."`).

## Final Deliverable
Clean up any temporary files you created in `/tmp` (leave the repo clean on `upstream/main` or detached clean state with `git status --short` empty, `0` `__pycache__`), and write a compact receipt (<= 60 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_post_and_stage3_receipt.txt`
containing:
- `UPSTREAM_MAIN_SHA=...`
- `PR_1A_URL=...`, `PR_1A_BRANCH=...`, `PR_1A_SHA=...`, `PR_1133_COMMENT_URL=...`
- `PR_90A_URL=...`, `PR_90A_BRANCH=...`, `PR_90A_SHA=...`
- For each of `49A`, `100A`, `98A`: `CLUSTER_PRS=...`, `BRANCH=...`, `HEAD_SHA=...`, `FILES_CHANGED=...`, `BEST_BOUND=...`, `CHECK_PAGES_DIFF=...`, `BODY_PATH=...`, `UPSTREAM_PR_OPENED=NO`, plus a 1-line `NOTE=...` if any ordering/nuance exists.
- `CLEANUP_OK=YES`
