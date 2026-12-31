# VIBE-NANO-SHIP-HAGIHARA-CONJ33 · Ship Verified Exact Positive-Ray Dichotomy for Hagihara's Conjecture 3.3 Failure Side to `Foundation-0/math0`

## Verified Source Bundle (Pure Blinded Cross-Family Audit: `P0:0`, all `5 P1 + 8 P2` closed)
Source directory (`9` files: 8 manifest entries + `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_ray_dichotomy/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `hagihara_conj33_ray_dichotomy/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B verify_bundle.py --check`, `python3 -I -O -B verify_bundle.py --check`, and `python3 -I -B -W error verify_bundle.py --check` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`8/8`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/hagihara-conj33-positive-ray-dichotomy` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-hagihara-conj33` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hagihara-conj33 2>/dev/null || rm -rf /dev/shm/wt-math0-hagihara-conj33`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/hagihara-conj33-positive-ray-dichotomy /dev/shm/wt-math0-hagihara-conj33 origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 9 files from `hagihara_conj33_ray_dichotomy/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into:
     `/dev/shm/wt-math0-hagihara-conj33/studies/hagihara_conj33_positive_ray_dichotomy/`
   - Inside `/dev/shm/wt-math0-hagihara-conj33/studies/hagihara_conj33_positive_ray_dichotomy/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check`
     - `sha256sum -c SHA256SUMS.txt` (`8/8` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md`:
     - Exact positive-ray dichotomy on the failure side of Hagihara's Conjecture 3.3 threshold (follow-up to PRs `#512` and `#515`): when the threshold fails strictly under the stated rational-coefficient, nonzero-`Q(n)`, and `P`-range hypotheses, an ultimately positive solution exists if and only if `Q` is eventually positive, and in that case the ultimately positive initial data form precisely one open ray on a one-dimensional line; when `Q` is eventually negative, every nonzero solution changes strict sign infinitely often.
     - Records three explicit errata (cubic discriminant two-sided band, coupling order, and boolean-vs-integer zero comparison) pinned to earlier commits.
     - Independent exact-arithmetic verification (`38/38` source mutations killed via `REJECT algebra` in BOTH engines, `8/8` certificate tamper refusals per engine, `12` crash controls with `crash_as_kill=0`, `8/8` SHA-256).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-hagihara-conj33` with a clean grounded commit message.
   - Push branch `feat/hagihara-conj33-positive-ray-dichotomy` to `origin`.
   - Draft the PR body to `/dev/shm/pr_hagihara_conj33_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_hagihara_conj33_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/hagihara-conj33-positive-ray-dichotomy --title "..." --body-file /dev/shm/pr_hagihara_conj33_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_hagihara_conj33_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_hagihara_conj33_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hagihara-conj33` and remove `/dev/shm/pr_hagihara_conj33_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_HAGIHARA_CONJ33_RAY_PR_RECEIPT.md`
