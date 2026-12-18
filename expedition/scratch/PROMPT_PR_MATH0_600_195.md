# Task: Open Clean `apros` PR on `Foundation-0/math0` for Erdős #600 & Erdős #195 (`vibe/mistral-5-0-flash`)

**MANDATORY FIRST STEP (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting ANY README or PR prose!

## Source Artifacts (Already Verified, `leanchecker --fresh` RC=0!)
1. **Erdős #600** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_hunt/`):
   - `FINDINGS.md`, `REPORT.md`, `lean_erdos600/Erdos600.lean` (1,602L Lean 4.37.1), `oracle_erdos600_primary.py`, `oracle_erdos600_independent.py`
2. **Erdős #195** (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/neon_erdos_num/`):
   - `FINDINGS.md`, `REPORT.md`, `lean_erdos195/Erdos195.lean` (pure-Init Lean 4.36.0), `oracle_a_erdos195.py`, `oracle_b_erdos195.py`

## Exact Steps
1. Check existing repo layout in `[REDACTED_SECRET:unix_home_path]/Projects/math0` (`git fetch origin`, inspect `git ls-tree origin/main` and recent Erdős PRs `#181`–`#185` via `gh pr view` to match the EXACT folder convention, e.g., `erdos-600-booksize-gaps/` & `erdos-195-monotone-aps/` or `erdos/...`!).
2. Create an isolated git worktree off `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_600_195` on branch `feat/erdos-600-195-lean-theorems` (DO NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/math0`'s working checkout!).
3. Stage cleanly both problem folders with:
   - `Erdos600.lean` (+ `lakefile.toml` / `lean-toolchain`) and `Erdos195.lean` (+ `lakefile.toml` / `lean-toolchain`),
   - All 4 exact zero-shared-code Python oracles (scrubbed of ANY `[REDACTED_SECRET:unix_home_path]` paths, ANY internal IDs `LPI-*`/`SOP-*`/`CS-*`/`W2-*`/`EXP-*`/`AUDIT-*`/`Track S*`/`KG-*`),
   - Clean `apros`-voiced `README.md` per folder (matching Raz's voice, concise, direct, honest scope — state clearly what is proved unconditionally in Lean 4 and what remains open!).
4. **Verify INSIDE the worktree BEFORE pushing:**
   - Run 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) on ALL 4 Python oracles — confirm RC=0, identical SHA-256, 0 bare `assert`s, 0 `__pycache__`!
   - Run `lake build` + `$HOME/.local/bin/leanchecker --fresh` on BOTH `Erdos600` and `Erdos195` wrapped in `host_resource_guard.py --pool lean --min-mem-gib 8` — confirm RC=0, `0 sorry`, `0 warnings`, `[propext, Classical.choice, Quot.sound]` only!
   - Run leak scan: confirm ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO `LPI-`, ZERO `SOP-`, ZERO `CS-`, ZERO `EXP-Q`, ZERO `Track S`, ZERO secrets, ZERO `__pycache__`/`.lake` tracked in `git status`!
5. Commit cleanly (do NOT commit `.lake/` build artifacts!), push branch `feat/erdos-600-195-lean-theorems` to `origin`, open a clean `apros`-voiced PR on `Foundation-0/math0` via `gh pr create`, then clean up the temporary worktree (`git worktree remove --force`).
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_600_195_RECEIPT.md` (`<=25` lines) with exact PR URL, branch, commit SHA, all verification receipts, and clean-scan confirmation!
