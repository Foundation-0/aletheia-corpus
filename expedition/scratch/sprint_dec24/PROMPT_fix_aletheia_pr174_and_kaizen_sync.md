# Task: Fix Foundation-0/aletheia PR #174 CI + Plugin Kaizen Sync Bugs (Off-Gemini Mechanical Maintainer)

## Objective
Fix two specific, verified maintenance defects reported by `kaizen_delta_14/FINDINGS.md`, with ZERO GPU use and ZERO edits to unrelated files:

### Part 1: Fix `Foundation-0/aletheia` PR #174 CI (`evidence-tracks` `track-s166` `PYTHON_HASH_MISMATCH`)
1. Inspect `Foundation-0/aletheia` PR #174 (`gh pr view 174 --repo Foundation-0/aletheia --json headRefName,baseRefName,mergeable,statusCheckRollup`) and inspect the failing `evidence-tracks` job (`runs/51736185434/job/159936253676` or latest run).
2. Create an isolated worktree or clone of `Foundation-0/aletheia` checked out on PR #174's head branch (NEVER touch `$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine` — that live CLI tree is intentionally preserved!).
3. Inspect `track-s166-aletheia-cs27-cs29-hardening/s166_cs27_cs29_audit.py` and its pinned cert/manifest to see why `PYTHON_HASH_MISMATCH` triggered after PR #174 updated guarded Python sources.
4. Recompute/refresh the pinned certificate/hashes cleanly (or run the track-s166 generator/auditor in `-I -B`, `-I -O -B`, `-I -B -W error` to verify 3x parity and zero regressions). Also check if PR #174 is cleanly mergeable against current `main` (do NOT force-close #171/#173; only rebase/resolve if PR #174 itself has conflicts against `main`).
5. Run the local pytest/audit test suite on PR #174's worktree, verify `verify_apros_gate.py --dupes` on any updated commit/PR text (`exit 0`, zero host paths, zero model/CLI names, zero internal IDs), push to PR #174's branch, and verify CI checks turn green (or note exact run URL).

### Part 2: Fix 2 Local Plugin Hygiene/Sync Bugs in `$HOME/.gemini/config/plugins/aletheia-research/`
1. Inspect `$HOME/.gemini/config/plugins/aletheia-research/tests/test_context_hygiene.py` around line 985 and `$HOME/.gemini/config/plugins/aletheia-research/data/devin_ro_config.json`. Determine cleanly whether `devin_ro_config.json` or the test assertion drifted (preserve `AGENTS.md` Rule 11: Devin RO config uses `swe-2-1` / free unlimited or fusion as documented in `AGENTS.md` — align the test or config faithfully so `test_context_hygiene.py` passes 100% across all 3 modes!).
2. Inspect `$HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py` around line 591 (and manifest collection):
   - Exclude `raw/`, `checkout/`, and `ship_*_wt/` subdirs from delta file enumeration so real deltas are not pushed past the 400-file cap.
   - In `unpushed_checkouts`, filter out commits already reachable from `origin/*` (e.g., detached peer clones like `nrdxp_grounding_necessity/checkout` whose commits live on upstream `origin/main`, or already-pushed PR worktrees).
   - Ensure `kaizen_mechanical_sync.py` prints a 1-line summary to stdout so `$HOME/.cache/kaizen_mechanical_sync.log` is non-empty when redirected.
3. Run `pytest` on `test_context_hygiene.py` + `kaizen_mechanical_sync.py --skip-corpus` in `-I -B`, `-I -O -B`, `-I -B -W error` (or `python3 -I -B -m pytest`), verify `0` failures and `agy plugin validate --strict` if available.
4. Remove stale pushed worktrees `$HOME/Projects/expedition/scratch/sprint_dec24/ship_d4_schureig_wt` and `$HOME/Projects/expedition/scratch/sprint_dec24/ship_cauchy_faddeev_wt` ONLY after confirming via `git rev-parse HEAD` vs GitHub PR #328 and PR #330 remote heads that zero unpushed commits exist.

## Deliverables
Write a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/FIX_ALETHEIA_PR174_KAIZEN_RECEIPT.md` summarizing:
- PR #174 commit SHA, track-s166 audit pass, CI run URL/status
- `test_context_hygiene.py` + `kaizen_mechanical_sync.py` test results
- Stale worktrees verified & cleaned
