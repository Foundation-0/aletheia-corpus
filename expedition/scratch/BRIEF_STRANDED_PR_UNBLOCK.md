# Brief: Unblock Stranded `APPROVED_BLOCKED` Core Org PRs (`continuum#23`, `verge#11`, `ground0#30/#31/#32/#33`)

**Role:** Core Repo Conflict & CI Resolution Engineer (`gemini-4-neon-xhigh`)
**Constraints:**
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `< 500 MiB` peak RSS.
- **ZERO COLLISIONS WITH ACTIVE WORKERS:** Do NOT touch `Foundation-0/continuum` worktree `[REDACTED_SECRET:unix_home_path]/Projects/continuum-all-datasets-wave` (Build 27 running), `Foundation-0/verge#14` (`[REDACTED_SECRET:unix_home_path]/Projects/verge-stability`), or `Foundation-0/ground0#42`! Use fresh isolated git worktrees under `[REDACTED_SECRET:unix_home_path]/Projects/tmp-pr-unblock-*` and clean them up (`git worktree remove`) when finished!
- **MANDATORY `SOP-24` (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing any PR comment/update. Zero internal IDs, zero host paths, zero secrets, zero weakened assertions or skipped tests!

## Tasks
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_GROUND0_ACCRUAL_DEC12.md` (`23L`) for the exact list of `APPROVED_BLOCKED` PRs.
2. Inspect and cleanly unblock (fix genuine CI failures or rebase/merge-conflict resolution onto `origin/main` while preserving 100% of every PR's math/proofs/tests):
   - **`Foundation-0/continuum#23`** (`APPROVED`, `fail=2`): Fetch PR `#23` branch into isolated worktree, diagnose the 2 failing CI checks, fix root causes cleanly, verify all tests pass locally, push, and confirm CI turns GREEN!
   - **`Foundation-0/verge#11`** (`APPROVED`, `CONFLICTING`): Fetch PR `#11`, merge `origin/main` resolving conflicts cleanly (zero dropped proofs/tests), verify all checks locally, push, and confirm CI GREEN!
   - **`Foundation-0/ground0#30` & `#31`** (`APPROVED`, `CONFLICTING`): Fetch and cleanly resolve merge conflicts against `origin/main`, verify `ground0` ledger/verify scripts (`100% PASS`), push, and confirm CI GREEN!
   - **`Foundation-0/ground0#32` & `#33`** (if open with actionable inline review feedback blocking `#34–#41`): Inspect inline review comments (`gh api`) and resolve concrete review items cleanly if straightforward, pushing verified fixes.
3. Do NOT force-push blindly if a PR is already superseded by `main` — if any PR's exact content is 100% superseded on `main`, document that honestly instead of creating duplicate noise.
4. Clean up all temporary worktrees (`git worktree remove`).
5. Write compact `<= 28`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_STRANDED_PR_UNBLOCK_DEC12.md` (PR-by-PR before/after CI & mergeable status + commit SHAs), then post `<= 8L` `[done]` + `swarm_wait` in your final turn.
