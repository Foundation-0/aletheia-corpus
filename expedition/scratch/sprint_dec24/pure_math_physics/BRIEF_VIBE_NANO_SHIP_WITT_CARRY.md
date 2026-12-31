# VIBE-NANO-SHIP-WITT-CARRY · Ship Verified All-Prime Witt Carry Obstruction Bundle to `Foundation-0/math0`

## Verified Source Bundle (Blinded Cross-Family Audit: `PASS | P0:0 | P1:0 | P2:4`)
Source directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/allprime_witt_carry_obstruction/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `allprime_witt_carry_obstruction/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, `python3 -I -B -W error run_r4.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`8/8`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and inspect `ls studies/` and `git log -n 5 --oneline origin/main` to match the repository's exact `studies/<name>/` naming and PR conventions (also check `gh pr list --repo Foundation-0/math0 --state open --limit 10` so there is zero branch or folder collision).
   - Remove any stale `/dev/shm/wt-math0-witt-carry` first, then create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/allprime-witt-carry-obstruction /dev/shm/wt-math0-witt-carry origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `allprime_witt_carry_obstruction/` cleanly into `/dev/shm/wt-math0-witt-carry/studies/allprime_witt_carry_obstruction/` (preserve clean `0644` permissions, zero `__pycache__`, zero `.pyc`, zero extra files).
   - Inside `/dev/shm/wt-math0-witt-carry/studies/allprime_witt_carry_obstruction/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error run_r4.py --check`
     - `sha256sum -c SHA256SUMS.txt`
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0/0`.
   - Confirm zero secrets, zero `/home/` paths, zero internal IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) anywhere in staged diff!
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Commit with a clean, grounded commit message (zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`).
   - Push branch `feat/allprime-witt-carry-obstruction` to `origin`.
   - Draft the PR body to `/dev/shm/pr_witt_carry_body.md` in Raz's prose (concise, exact mathematical findings: quotient Witt-carry obstruction class, universal odd-prime codimension-one proof, universal thin-mode lifting, global-locus fullness, finite replays through `p=17`, 3-mode R4 verification & mutation counts; zero em/en dashes or spaced `--`, zero internal IDs, zero model/agent/CLI names, zero `/home/` paths, zero `@`-mentions).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_witt_carry_body.md` and confirm **`0` failures, `0` warnings** BEFORE creating the PR!
   - Open the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/allprime-witt-carry-obstruction --title "..." --body-file /dev/shm/pr_witt_carry_body.md`.
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/pr_witt_carry_live.md` and verify it passes `verify_apros_gate.py --dupes --strict` with **`0` failures, `0` warnings**! (If anything fails, edit the PR body and re-verify until `0/0`!).
5. **Cleanup & Receipt:**
   - Remove the temporary worktree cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove /dev/shm/wt-math0-witt-carry` and `rm -f /dev/shm/pr_witt_carry_body.md /dev/shm/pr_witt_carry_live.md`.
   - Write a concise `<= 18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_WITT_CARRY_PR_RECEIPT.md` containing: PR URL, PR number, branch name, commit SHA, exact directory path in repo, 3-mode R4 stdout SHA, `SHA256SUMS.txt` `8/8 OK`, `PYCACHE=0`, and staged+live `apros 0/0` verification.
