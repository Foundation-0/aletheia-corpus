# Ship Verified & Approved 3rd-Party Contribution Wave 1 (`LPI-416`)

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every command at `<= 45s` (`timeout 45`).
- PI explicitly approved posting these verified 3rd-party PRs / issues / comments (`LPI-416`).
- Use ONLY the audited, `apros 0/0`-verified texts and patches in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/`. Do NOT invent extra text or leaks!
- Git author MUST be `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers.
- Work in `/tmp/ship_3p_wave1/` and delete it when done.

## 4 Approved Contributions to Post Cleanly

### 1. PR to `heht24-cyber/fmm-oblique-records` (MIT)
- Source files: `fmm_pr1_title.txt`, `fmm_pr1_body.md`, `fmm_pr1.patch` in `third_party_staged/`.
- Fork `heht24-cyber/fmm-oblique-records` under `ahrazzle` (or sync existing fork cleanly with upstream `main`/`master` via `gh repo fork heht24-cyber/fmm-oblique-records --clone=false` then clone to `/tmp/ship_3p_wave1/fmm-oblique-records/`).
- Create branch `fix/sparse-reader-validation` off upstream default branch HEAD.
- Apply `fmm_pr1.patch` (`git apply`), verify tests pass under all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`), confirm `git status` has zero untracked cache files, commit with clean commit message (no `Co-Authored-By`), push branch to fork `origin`, and open PR against `heht24-cyber/fmm-oblique-records` using `fmm_pr1_title.txt` and `fmm_pr1_body.md`.
- Record exact live PR URL + head commit SHA.

### 2. PR to `dronperminov/fastmatrixmultiplication` (MIT)
- Source files: `fmm_pr2_title.txt`, `fmm_pr2_body.md`, `fmm_pr2.patch` in `third_party_staged/`.
- Fork `dronperminov/fastmatrixmultiplication` under `ahrazzle` (sync with upstream default branch), clone to `/tmp/ship_3p_wave1/fastmatrixmultiplication/`.
- Create branch `fix/rational-mod2-parity` off upstream default branch HEAD.
- Apply `fmm_pr2.patch` (`git apply`), verify tests pass under all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`), confirm zero untracked cache files, commit cleanly (no `Co-Authored-By`), push branch to fork, and open PR against `dronperminov/fastmatrixmultiplication` using `fmm_pr2_title.txt` and `fmm_pr2_body.md`.
- Record exact live PR URL + head commit SHA.

### 3. Unified Technical Issue on `Cyphrme/factoring-trust`
- Source files: `cyphrme_issue_title.txt`, `cyphrme_issue_body.md` in `third_party_staged/`.
- Double-check `gh issue list --repo Cyphrme/factoring-trust` still has 0 matching issues.
- Post ONE clean issue via `gh issue create --repo Cyphrme/factoring-trust --title "$(cat cyphrme_issue_title.txt)" --body-file cyphrme_issue_body.md`.
- Record exact live issue URL.

### 4. Technical Comment on `jschmied/slrn#135`
- Source file: `slrn135_comment.md` in `third_party_staged/`.
- Double-check `gh issue view 135 --repo jschmied/slrn --comments` still shows we haven't commented.
- Post comment via `gh issue comment 135 --repo jschmied/slrn --body-file slrn135_comment.md`.
- Record exact live comment URL.

## Ledger Update & Receipt
- Append a crisp section to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` recording all 4 live URLs, commit SHAs, and date `2026-12-28`.
- Delete `/tmp/ship_3p_wave1/`.
- Write a concise receipt (`<= 35` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/third_party_staged/NANO_SHIP_3P_WAVE1_RECEIPT.md`
  with all 4 live clickable URLs and verification status!
