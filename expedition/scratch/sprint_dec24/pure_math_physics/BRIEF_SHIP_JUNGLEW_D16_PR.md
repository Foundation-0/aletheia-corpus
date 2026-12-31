# Ship Verified Bundle: `studies/jung_lew_rigidity_d16/` -> `Foundation-0/math0` PR

## Read First (MANDATORY)
1. External writing rules (`SOP-24` — follow strictly on PR title & body):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. Verified bundle directory to ship verbatim (`8` sealed files + `SHA256SUMS.txt` = `9` files; entry point `verify_bundle.py`; 3-mode `--check` stdout SHA `2dba3fa868e9aea5364e051a470d2755e03064d79c06afaec1d2a324a9e40fb2`; `49` source mutants detected + `10` certificate edits refused + `9` exception controls `crash_as_kill=0` + `48` refusals; `apros 0/0`, `PYCACHE=0`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/`
   Read `README.md` and `STUDY_REPORT.md` so the PR title and body reflect the exact proved theorems (generic rigidity classification through dimension 16, exact all-dimension triple-overlap rigidity criterion, infinite family `(9j-1, 6^j)`), literature attribution (Jung, Lew, Kalai, rigidity matroids), and honest scope.

## Target Repository & Isolation
- Local git clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`
- Remote: `Foundation-0/math0`
- **NEVER edit or checkout inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` directly!**
- Fetch fresh `origin/main` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`), verify branch `feat/jung-lew-rigidity-d16` does not exist on origin or locally, verify `studies/jung_lew_rigidity_d16/` does not exist on `origin/main`.
- Create an isolated worktree at `/dev/shm/wt-math0-junglew-d16` off `origin/main` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -b feat/jung-lew-rigidity-d16 /dev/shm/wt-math0-junglew-d16 origin/main`).
- Copy ALL `9` files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/junglew_d16_rigidity_upgrade/` into `/dev/shm/wt-math0-junglew-d16/studies/jung_lew_rigidity_d16/` (preserving exact bytes, excluding any `__pycache__`/`*.pyc`, ensuring mode `0644` for regular files).

## Pre-Push Verification (Inside `/dev/shm/wt-math0-junglew-d16/studies/jung_lew_rigidity_d16/`)
Under `PYTHONDONTWRITEBYTECODE=1`:
1. `sha256sum -c SHA256SUMS.txt` -> 100% OK (`8/8` sealed files).
2. Run 3-mode verification (`python3 -I -B verify_bundle.py --check`, `python3 -I -O -B verify_bundle.py --check`, `python3 -I -B -W error verify_bundle.py --check`) -> ALL exit 0, empty stderr, byte-identical stdout matching SHA-256 `2dba3fa868e9aea5364e051a470d2755e03064d79c06afaec1d2a324a9e40fb2`.
3. Verify `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
4. Verify `apros` gate on staged `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md STUDY_REPORT.md` -> `0` failures, `0` warnings.
5. Inspect staged diff for ANY secrets, `/home/` paths, or internal tracking IDs (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) outside intentional scanner regex test fixtures.

## Commit, Push, & Open PR
1. Stage `studies/jung_lew_rigidity_d16/`, commit with a clean technical message (zero internal IDs, zero model/vendor/agent names, zero em/en dashes), push `feat/jung-lew-rigidity-d16` to `origin`.
2. Draft the PR body to `/dev/shm/pr_body_junglew_d16.md` in crisp, honest British/Raz prose per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Zero em/en dashes or spaced `--`, zero internal IDs (do NOT write `R4` or internal IDs!), zero model/vendor/agent names, zero `/home/` paths, zero `@`-mentions.
   - State the exact dimension-16 classification, the exact all-dimension triple-overlap criterion, the infinite family `(9j-1, 6^j)`, independent exact arithmetic verification + mutation/refusal counts, and honest scope.
3. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_junglew_d16.md` -> MUST exit 0 with **`0` failures, `0` warnings** BEFORE calling `gh pr create`!
4. Create the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/jung-lew-rigidity-d16 --title "..." --body-file /dev/shm/pr_body_junglew_d16.md`.
5. **Post-PR Live Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/pr_body_junglew_d16_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_body_junglew_d16_live.md` -> MUST pass **`0` failures, `0` warnings**!
6. Clean up `/dev/shm/wt-math0-junglew-d16` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-junglew-d16`) and `/dev/shm/pr_body_junglew_d16*.md` so main working tree stays untouched.
7. Write a concise `<= 20`-line ship receipt (PR URL, PR number, branch, commit SHA, file count, 3-mode stdout SHA256, `SHA256SUMS.txt` `8/8`, staged+live `apros 0/0`, `PYCACHE=0`, secret scan result) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_JUNGLEW_D16_PR_RECEIPT.md`
