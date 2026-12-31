# VIBE-NANO-SHIP-WITT-MIN · Ship Verified Witt Carry Minimality & Separation Bundle to `Foundation-0/math0`

## Verified Source Bundle (Blinded Cross-Family Audit: `P0:0`, all `3 P1 + 4 P2` closed)
Source directory (`9` files: 8 manifest entries + `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/witt_carry_minimality_and_separation/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `witt_carry_minimality_and_separation/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, and `python3 -I -B -W error run_r4.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`8/8`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/witt-carry-minimality-separation` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-witt-min` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-witt-min 2>/dev/null || rm -rf /dev/shm/wt-math0-witt-min`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/witt-carry-minimality-separation /dev/shm/wt-math0-witt-min origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `witt_carry_minimality_and_separation/` cleanly (preserving exact filenames!) into:
     `/dev/shm/wt-math0-witt-min/studies/witt_carry_minimality_and_separation/`
   - Inside `/dev/shm/wt-math0-witt-min/studies/witt_carry_minimality_and_separation/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error run_r4.py --check`
     - `sha256sum -c SHA256SUMS.txt` (`8/8` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Ground the PR title and body strictly in `README.md`:
     - First binary length with nonzero Witt carry: `13 <= L_2^* <= 28` (`38,813` simultaneous lift checks; lengths `13..27` open).
     - Exact dimension-3 binary factor minimum `28`, forcing both other factor spans to have dimension `>= 7`.
     - Global binary unions incomparable in the cube of side `28` (Witt-only tensor of weight `541` vs degree-one-only tensor), plus prime-field forcing of a Witt-only tensor in the cube of side `L`, and the seven-label relaxation projector/cubic checks.
     - Reference follow-up context to PR `#538` cleanly if appropriate; zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in prose!
   - Commit inside `/dev/shm/wt-math0-witt-min` with a clean grounded commit message.
   - Push branch `feat/witt-carry-minimality-separation` to `origin`.
   - Draft the PR body to `/dev/shm/pr_witt_min_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_witt_min_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/witt-carry-minimality-separation --title "..." --body-file /dev/shm/pr_witt_min_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_witt_min_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_witt_min_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-witt-min` and remove `/dev/shm/pr_witt_min_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_WITT_MIN_PR_RECEIPT.md`
