# VIBE-NANO-SHIP-A27-6-11 · Ship Verified `A(27, 6, 11) <= 65,719` Exact Record + Lean Bundle to `Foundation-0/math0`

## Verified Source Bundle (Blinded Audit: `PASS_WITH_FIXES | P0:0 | P1:2 | P2:3` -> All 5 Hygiene Fixes Closed & Verified on `0444/0555` RO Copy!)
Source directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/a27_6_11_exact_record/`

## CRITICAL SAFETY RULE
NEVER invoke `leanchecker --help` (Lean 4.37.1 ignores `--help` and replays the entire toolchain using 16 GB RAM!). Use ONLY `run_r4.py --check` and `probe_release.py`.

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Confirm source integrity (read-only):**
   Inside `a27_6_11_exact_record/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`10/10`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `gh pr list --repo Foundation-0/math0 --state open --limit 10` to ensure zero branch or folder collision.
   - Remove any stale `/dev/shm/wt-math0-a27-6-11` first, then create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/a27-6-11-exact-record /dev/shm/wt-math0-a27-6-11 origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 11 files from `a27_6_11_exact_record/` cleanly into `/dev/shm/wt-math0-a27-6-11/studies/a27_6_11_exact_record/` (mode `0644`, zero `__pycache__`, zero `.pyc`, zero extra files).
   - Inside `/dev/shm/wt-math0-a27-6-11/studies/a27_6_11_exact_record/`, run under `PYTHONDONTWRITEBYTECODE=1`:
     - `python3 -I -B run_r4.py --check`
     - `python3 -I -O -B run_r4.py --check`
     - `python3 -I -B -W error run_r4.py --check`
     (Confirm byte-identical stdout, empty stderr, exit 0!)
     - `sha256sum -c SHA256SUMS.txt` -> `10/10` OK.
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0/0`.
   - Confirm zero secrets, zero `/home/` paths, zero internal IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) anywhere in staged diff!
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Read `README.md` and `MANUSCRIPT.md` briefly so all numbers (bound `65,719`, prior published `66,078`, ordinary LP `66,079`, single-set baseline `65,756`, improvement of `359`, 15 axiom-free Lean theorems, mutation/probe counts) are 100% exact!
   - Commit with a clean, grounded commit message (zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`).
   - Push branch `feat/a27-6-11-exact-record` to `origin`.
   - Draft the PR body to `/dev/shm/pr_a27_body.md` in Raz's prose (concise, exact mathematical findings, Lean 4.37.1 kernel + fresh `Lean.Replay` verification, Brouwer table comparison `66,078 -> 65,719`, 3-mode R4 parity & probe counts; zero em/en dashes or spaced `--`, zero internal IDs, zero model/agent/CLI names, zero `/home/` paths, zero `@`-mentions).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_a27_body.md` and confirm **`0` failures, `0` warnings** BEFORE creating the PR!
   - Open the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/a27-6-11-exact-record --title "..." --body-file /dev/shm/pr_a27_body.md`.
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/pr_a27_live.md` and verify it passes `verify_apros_gate.py --dupes --strict` with **`0` failures, `0` warnings**! (If anything fails, edit the PR body and re-verify until `0/0`!).
5. **Cleanup & Receipt:**
   - Remove the temporary worktree cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove /dev/shm/wt-math0-a27-6-11` and `rm -f /dev/shm/pr_a27_body.md /dev/shm/pr_a27_live.md`.
   - Write a concise `<= 18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_A27_6_11_PR_RECEIPT.md` containing: PR URL, PR number, branch name, commit SHA, exact directory path in repo, 3-mode R4 stdout SHA, `SHA256SUMS.txt` `10/10 OK`, `PYCACHE=0`, and staged+live `apros 0/0` verification.
