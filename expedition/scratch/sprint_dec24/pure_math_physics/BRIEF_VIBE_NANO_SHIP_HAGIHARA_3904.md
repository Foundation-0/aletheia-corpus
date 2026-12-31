# VIBE-NANO-SHIP-HAGIHARA-3904 · Ship Verified Exact Positivity Range for Hagihara's Example 3.7 Over All Real Parameters to `Foundation-0/math0`

## Verified Source Bundle (Pure Blinded Cross-Family Audit: `P0:0`, all `3 P1 + 5 P2` closed)
Source directory (`9` files: 8 manifest entries + `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_3904_exact_positivity/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `hagihara_3904_exact_positivity/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B run_r4.py --check`, `python3 -I -O -B run_r4.py --check`, and `python3 -I -B -W error run_r4.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`8/8`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/hagihara-exact-positivity-all-real` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-hagihara-3904` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hagihara-3904 2>/dev/null || rm -rf /dev/shm/wt-math0-hagihara-3904`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/hagihara-exact-positivity-all-real /dev/shm/wt-math0-hagihara-3904 origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `hagihara_3904_exact_positivity/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-hagihara-3904/studies/hagihara_exact_positivity_all_real/`
   - Inside `/dev/shm/wt-math0-hagihara-3904/studies/hagihara_exact_positivity_all_real/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B run_r4.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error run_r4.py --check`
     - `sha256sum -c SHA256SUMS.txt` (`8/8` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md`:
     - Exact characterization over all real parameters of Hagihara's Example 3.7: the sequence is strictly positive at every index if and only if `t >= alpha`, where `alpha` is the unique negative root of `(1 + t)^3 - 27 t^2 = 0`.
     - Proof via exact contour/constant-term sum-of-squares positivity, ramified branch & modulus crossover, plus explicit errata correcting prior Lemma L5 and Theorem C dominance wording (follow-up to PR `#511`).
     - Independent verification via sparse polynomial products/rational elimination vs polynomial evaluation grids/Bareiss elimination/power-series recurrence (`28/28` source mutations killed per verifier, `12/12` certificate refusals, `12/12` crash controls, `8/8` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-hagihara-3904` with a clean grounded commit message.
   - Push branch `feat/hagihara-exact-positivity-all-real` to `origin`.
   - Draft the PR body to `/dev/shm/pr_hagihara_3904_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_hagihara_3904_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/hagihara-exact-positivity-all-real --title "..." --body-file /dev/shm/pr_hagihara_3904_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_hagihara_3904_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_hagihara_3904_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hagihara-3904` and remove `/dev/shm/pr_hagihara_3904_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_HAGIHARA_3904_ALL_REAL_PR_RECEIPT.md`
