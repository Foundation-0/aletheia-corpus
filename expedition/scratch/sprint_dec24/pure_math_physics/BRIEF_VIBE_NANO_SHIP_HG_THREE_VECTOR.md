# VIBE-NANO-SHIP-HG-THREE-VECTOR · Ship Verified Three-Vector Hodge-Grothendieck Exact-Arithmetic Certificates to `Foundation-0/math0`

## Verified Source Bundle (Pure Blinded Cross-Family Audit: `P0:0`, all `6 P1 + 9 P2` closed)
Source directory (`10` files: 9 manifest entries + `SHA256SUMS.txt`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hodge_grothendieck_r4_clean/`

## Mission (Strict Isolation via `/dev/shm` Git Worktree)
1. **Fresh local replay in source dir (read-only):**
   Inside `hodge_grothendieck_r4_clean/`, under `PYTHONDONTWRITEBYTECODE=1`, verify:
   - `python3 -I -B run_r4.py --check --jobs 2`, `python3 -I -O -B run_r4.py --check --jobs 2`, and `python3 -I -B -W error run_r4.py --check --jobs 2` all exit 0 with byte-identical stdout and empty stderr.
   - `sha256sum -c SHA256SUMS.txt` -> 100% OK (`9/9`).
   - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md` -> `0` failures, `0` warnings.
2. **Prepare isolated git worktree on `Foundation-0/math0`:**
   - Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`, run `git fetch origin` and check `git ls-remote --heads origin feat/hodge-grothendieck-three-vector-obstructions` and `ls studies/`.
   - Remove any stale `/dev/shm/wt-math0-hg-3vec` first (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hg-3vec 2>/dev/null || rm -rf /dev/shm/wt-math0-hg-3vec`).
   - Create an isolated worktree:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/hodge-grothendieck-three-vector-obstructions /dev/shm/wt-math0-hg-3vec origin/main`
   - Do NOT touch the main working directory of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!
3. **Stage and verify inside worktree:**
   - Copy all 10 files from `hodge_grothendieck_r4_clean/` cleanly (preserving exact filenames so `SHA256SUMS.txt` stays 100% intact!) into a DISTINCT directory that does not collide with `#540`:
     `/dev/shm/wt-math0-hg-3vec/studies/hodge_grothendieck_three_vector_obstructions/`
   - Inside `/dev/shm/wt-math0-hg-3vec/studies/hodge_grothendieck_three_vector_obstructions/`, re-run:
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B run_r4.py --check --jobs 2`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error run_r4.py --check --jobs 2`
     - `sha256sum -c SHA256SUMS.txt` (`9/9` OK)
     - `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md` (`0/0`)
   - Confirm zero secrets, zero `/home/` paths in tracked files, zero internal tracking IDs (`LPI-`, `SOL-`, `OPUS-`, `ASTRA-`, `VIBE-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) in `.md` files.
4. **Commit, push, and open PR (with strict `apros` gate on staged AND live PR body!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Ground the PR title and body strictly in `README.md` and `STUDY_REPORT.md`:
     - Three independent exact-arithmetic certificate studies complementing PR `#540`:
       1. Seidel spectra (`PARTIAL`: one spectrum excluded by trace congruence; realizability of the passing spectrum and feasibility of the rational degree-three moment problem remain explicitly open).
       2. Framed extensions and table positivity (exact framed recovery, explicit rank-two counterexample, background-dependent separation windows).
       3. Coxeter cone and Albert algebra / octonion geometry (oriented Fano triples, explicit 27 primitive facet normals with determinants `640` and `64` under stated row scalings, explicit skew forms, and honest Coxeter citation for full facet completeness).
     - Zero internal IDs, zero model/CLI names, zero em/en dashes or spaced `--`, zero internal `R4` jargon in PR title or body prose!
   - Commit inside `/dev/shm/wt-math0-hg-3vec` with a clean grounded commit message.
   - Push branch `feat/hodge-grothendieck-three-vector-obstructions` to `origin`.
   - Draft the PR body to `/dev/shm/pr_hg_3vec_body.md` in Raz's concise prose (`apros`).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_hg_3vec_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/hodge-grothendieck-three-vector-obstructions --title "..." --body-file /dev/shm/pr_hg_3vec_body.md`
   - Fetch the LIVE PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_hg_3vec_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_hg_3vec_live.md` -> MUST pass `0/0`! (If not, `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hg-3vec` and remove `/dev/shm/pr_hg_3vec_*.md`.
   - Write a concise `<= 18`-line receipt containing the PR URL, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` count, staged+live `apros 0/0`, and `PYCACHE=0` to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_HG_THREE_VECTOR_PR_RECEIPT.md`
