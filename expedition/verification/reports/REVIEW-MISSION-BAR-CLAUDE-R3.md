# External PR Review Report: `Proven-Commons/mission` Bar Hardening R3 (`HEAD 88f0a752`)

- **Report ID:** `REVIEW-MISSION-BAR-CLAUDE-R3`
- **Date (UTC):** `2026-11-25T09:20Z`
- **Reviewer Provenance:** Anthropic **Claude Code** (`claude 2.1.332`, `--effort high`, `--tools "Read,Grep,Glob,Bash" --disallowedTools "Edit,Write,NotebookEdit"`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/proven-commons-mission-bar-hardening` (`HEAD 88f0a7528c60330e68b77fa18d65a13e707fecab` vs `origin/main @ 7a9e13a`)
- **Prior Rounds:** `REVIEW-MISSION-BAR-ML4.md` (`APPROVE`), `REVIEW-MISSION-BAR-CLAUDE.md` (`REQUEST_CHANGES` — B1/B2), `REVIEW-MISSION-BAR-CLAUDE-R2.md` (`REQUEST_CHANGES (small)` — R1–R4)
- **Verdict:** **`APPROVE`** (with one non-blocking pre-existing follow-up to file)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files; `/tmp` scratch deleted)

---

## Verdict: **APPROVE**, with one follow-up to file

I reviewed HEAD `88f0a752` against `origin/main` (`7a9e13a`). It closes B1, B2 and R1–R4, and I found no regressions or merge conflicts. I found one gap of the same kind as B1 that this commit doesn't close. It already exists on `main`, so it doesn't block this sign-off, but the commit message overstates the coverage.

### Live test results
- **HEAD:** `PYTHONDONTWRITEBYTECODE=1 python3 -B -m unittest discover -s tests` ran **124 tests: OK, 10 skipped**. All 10 skips are Lean end-to-end tests gated behind `BAR_LEAN=1`. All 19 tests in `test_bar_hardening.py` pass.
- **HEAD merged with PR #25:** **140 tests: OK, 10 skipped.**
- `git status --porcelain` is empty before and after.

### 1. B1 and B2 stay closed
- **B1 (`srcDir`):** `bar/check.py:362` accepts only `value not in (".", "./")`. My probe accepted `"."` and `"./"` and rejected all of these: `""`, `".//"`, `"./."`, `".\\"`, `"./.lake"`, `"src"`, `"../x"`, `"/abs"`, `1`, `true`, `["."]`. A `lean_lib` written as a single table instead of a list is rejected (`:371`).
- **B2 (`spec_hash` framing):**
  - `spec_hash` calls `validate_bar` first (`:259`).
  - `spec.code` entries can't contain whitespace or control characters (`:130`). I also checked NBSP, U+2028, U+0085 and the empty string; all are rejected.
  - `code` is now `sorted(...)` with no `str()` coercion (`:267`).
  - `[[trusted]]` entries are written as canonical JSON with `ensure_ascii=True` and no `default=str` (`:272-275`), so a U+2028 inside `reason` is escaped and can't break the framing.
  - Remote reviews: the bar.toml at the reviewed commit is validated before use (`:665-668`). Hashing with that bar.toml (`then`) rather than the current one is the right choice: hashing with the current one would carry post-review `[[trusted]]` edits into the old hash and reopen the bypass.

### 2. R1–R4 closed
| Item | Evidence |
|---|---|
| **R1** `reason` required | `:170` requires `file`, `feature` and `reason`, matching `playbook/verified-bar.md:15` ("listed … with its reason"). `test_check.py:502` already supplies `reason`. `test_check.py:663` expects exit 2 and overwrites `bar.toml` anyway, so both still pass. The template entry at `bar/template/bar.toml:47` includes `reason`. |
| **R2** `.strip()` applied uniformly | `:172` uses one loop for all three fields. `test_bar_hardening.py:412-414` rejects `"   "` for each field. |
| **R3** control-character tests | `test_bar_hardening.py:428-455` covers `spec.files` (`\n`), `project.page` (`\n`), `entry_points` (`\t`) and `tests.files` (`\r`). It also calls `spec_hash` directly with a bad `code` entry, a bad path and a `[[trusted]]` entry missing `reason`; all three raise `ProjectError`. |
| **R4** two-review fixture | `test_bar_hardening.py:457-495`. The older review's `bar.toml` doesn't parse, and the newer review must PASS citing `good_sha[:12]`. The test would fail without the try/except, because the parse error would reach the outer `except` and the result would be SKIP. |

### 3. Merges with PR #25 and PR #37
- `git merge-tree` against PR #25 (`9c94fd71`) and PR #37 (`87f4cdf0`) both exit 0 with no conflicts. PR #37 only touches docs.
- One thing to know about the PR #25 merge (not blocking): PR #25 adds `mine = [latest]`, so only the latest review reaches the loop. The R4 skip path then only applies if that latest review is malformed, and in that case the check fails closed (open, or FAIL once verified). The R4 test still passes on the merged tree.

### Follow-up to file (not blocking)
The commit message says no `.lake/` or `.git/` path can hide Lean sources, but `roots`, `root` and `globs` can still point there. Module names written with guillemets resolve under the project root:
- `[[lean_lib]] roots = ["«.lake».hidden.Evil"]`
- `[[lean_exe]] root = "«.git».Evil"`
- `globs = ["«.lake».+"]`

`lakefile_problems` returns no problem for any of these (I confirmed this with a probe), and `lean_files()` (`:337`) skips `.lake` and `.git`. So if Lake does build `.lake/hidden/Evil.lean`, it would never be scanned. I haven't confirmed that Lake builds it, because the Lean tests are skipped here. This was already possible on `main`, so it's not a regression. Suggested fix: reject any module name in `roots`, `root` or `globs` whose first part starts with `.`, or that contains `«`.

### Read-only note
The working tree, index and refs are untouched. `git merge-tree --write-tree` did add a few unreferenced objects to `.git/objects`; `git gc` will prune them. My probe script and the extracted merge tree lived in `/tmp` and are deleted.
