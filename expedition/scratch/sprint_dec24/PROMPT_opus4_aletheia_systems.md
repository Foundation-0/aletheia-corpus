# Task: Aletheia Systems & Velocity Engine Evolution Pass (`--scope systems`)

**Scope:** Pure CLI/Python software engineering, static verification, test suites, hygiene tooling, and plugin validation (`--scope systems`). Do NOT touch the GPU or unrelated directories.

## Context & Known Issues to Fix Cleanly
1. **`[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`:**
   - Currently has **18 dirty files** (13 modified + 5 untracked including `law2b_rescue_guard.py`, `sop12_guard.py`, and 3 test files) on branch `feat/claims-lock-and-planted-faults` (`2` commits ahead, `53` behind `main` or remote).
   - Inspect `git status`, `git log -n 5 --oneline`, and `git diff --stat` carefully! Do NOT lose a single line of legitimate work (`law2b_rescue_guard.py`, `sop12_guard.py`, `claims-lock`, tests).
   - Audit every modified & untracked file for code quality, `0` bare `assert`s in production modules, `3x -I` R4 compatibility (`-I -B`, `-I -O -B`, `-I -B -W error`), edge cases, and subtle bugs! Strengthen and complete the tests (`pytest` / `unittest`).
   - Check whether `origin/main` has moved ahead and whether rebasing/merging cleanly onto `main` in a separate clean branch (e.g. `feat/claims-lock-law2b-sop12-hardening`) produces a clean, green, conflict-free PR on the velocity-engine repo (verify remote URL with `git remote -v` first — ONLY push if it belongs to one of our 6 public orgs: `siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`! Never push to 3rd-party repos!).
2. **`AGENTS.md` Byte-Budget Headroom Crisis (`23,994 / 24,000 B` — only `6 B` left!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` AND `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/skills/aletheia-research/SKILL.md`.
   - Measure exact current sizes (`wc -c`). Note the hard constraint: `AGENTS.md` must stay `< 24,000 B` (and check whatever exact byte gate `agy plugin validate --strict` or `epistemic_health_check.py` checks!).
   - Tightly edit `AGENTS.md` to reclaim **`>= 900 B` of headroom (`<= 23,100 B`)** through pure lossless phrasing tightening (deduplicating repeated CLI flags / shortening redundant boilerplate while keeping **100.0% of all 5 Laws, all 29 SOPs, every single hard constraint, every model ban/H4 rule, every numeric cap, and every script path 100% intact!**).
   - Backup `AGENTS.md` before editing (`scratch/sprint_dec24/AGENTS.md.bak`), verify `diff -u` line-by-line, and run `agy plugin validate --strict` + `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` + `aletheia diagnose` to prove `HEALTHY 100.0` with `0` warnings/errors!
3. **Fix `kaizen_mechanical_sync.py` Unpushed-Commits Ref-Counting Bug (`kaizen-delta-12` Finding #4):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` (or `expedition/scripts/kaizen_mechanical_sync.py`) where `unpushed_commits.math0=8` disagreed with `git rev-list HEAD --not --remotes = 0` (likely counting local branches/detached commits or stashes inaccurately without distinguishing current `HEAD` vs stale local branches!).
   - Fix cleanly so it reports exact `head_unpushed` vs `local_branch_unpushed` accurately, add a unit test, and verify `python3 -I -B kaizen_mechanical_sync.py --dry-run --skip-corpus` runs cleanly in `<10s` with `exit 0`!
4. **Systems-Level Architecture Recommendations (1-Page Actionable Upgrade Memo):**
   - While auditing `aletheia-s168-velocity-engine` + `~/.gemini/config/plugins/aletheia-research/`, note the top 3 concrete high-leverage architectural upgrades (e.g., faster CLI startup, cleaner fail-closed hook guards, deterministic audit replay) with exact file:line citations — implement any safe, self-contained, fully tested ones directly if time permits!

## Verification & Receipt
- Run full test suite on `aletheia-s168-velocity-engine` (`pytest` + `3x -I` R4 on modified files, `0` bare asserts in prod modules, `PYCACHE=0`).
- Run `agy plugin validate --strict`, `reanchor_receipt.py`, and `kaizen_mechanical_sync.py --dry-run --skip-corpus`.
- If a clean PR was opened on our org repo for velocity-engine, run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`) on the PR body and include `> Automated posting by agentic team with human oversight.`.
- Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/OPUS56_ALETHEIA_SYSTEMS_RECEIPT.md` with exact byte counts, diffs, test pass counts, PR URL (if pushed), and SHA-256 checksums.
