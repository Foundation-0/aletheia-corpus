# Ship Verified Bundle: `studies/hodge_grothendieck_frontier/` -> `Foundation-0/math0` PR

## Read First (MANDATORY)
1. External writing rules (`SOP-24` — follow strictly on PR title & body):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. Verified bundle directory to ship verbatim (`25` files, `SHA256SUMS.txt` `25/25`, 3-mode R4 PASS stdout SHA `42282559c3ac38a4c0f4466a23f968f6f28b44974e2b4cb4e54f01d46dae499f`, `apros` `0/0`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/`
   Read `README.md`, `STUDY_REPORT.md`, and the top 60 lines of `MANUSCRIPT.md` so the PR summary accurately reflects the exact verified claims, scope, and open questions.

## Target Repository & Isolation
- Local git clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`
- Remote: `Foundation-0/math0`
- **NEVER edit or checkout inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` directly!**
- Create an isolated git worktree at `/dev/shm/wt-math0-hg-frontier` based on fresh `origin/main` (first `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`, verify branch `feat/hodge-grothendieck-frontier` does not already exist on origin or locally, verify `studies/hodge_grothendieck_frontier/` does not exist on `origin/main`).
- Copy ALL files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/lpi443_hg_frontier_clean/` into `/dev/shm/wt-math0-hg-frontier/studies/hodge_grothendieck_frontier/` (preserving exact bytes, excluding any `__pycache__`/`*.pyc`, ensuring mode `0644` for regular files).

## Pre-Push Verification (In `/dev/shm/wt-math0-hg-frontier/studies/hodge_grothendieck_frontier/`)
Under `PYTHONDONTWRITEBYTECODE=1`:
1. `sha256sum -c SHA256SUMS.txt` -> 100% OK (`25/25`, matching total file count minus `SHA256SUMS.txt` = 25 files total? Note: verify exact `SHA256SUMS.txt` entries match every sibling file in the directory!).
2. Run 3-mode R4 check (`python3 -I -B run_r4.py --check --jobs 2`, `-I -O -B`, `-I -B -W error`) -> verify exit 0, empty stderr, byte-identical stdout matching `42282559c3ac38a4c0f4466a23f968f6f28b44974e2b4cb4e54f01d46dae499f`.
3. Verify `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
4. Verify `apros` gate on staged `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md STUDY_REPORT.md` -> `0` failures, `0` warnings.
5. Check staged diff for ANY secrets, `/home/` paths, or internal IDs (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) outside intentional scanner regex test fixtures.

## Commit, Push, & Open PR
1. Stage `studies/hodge_grothendieck_frontier/`, commit with a clean technical message (zero internal IDs, zero model/vendor names, zero em/en dashes), push `feat/hodge-grothendieck-frontier` to `origin`.
2. Draft the PR body to `/dev/shm/pr_body_hg_frontier.md` in crisp, honest British/Raz prose per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Zero em/en dashes or spaced `--`
   - Zero internal IDs, zero model/vendor/agent names, zero `/home/` paths, zero `@`-mentions
   - State exact proved results, exact computational verifications, and explicit open questions cleanly.
3. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_hg_frontier.md` -> MUST pass **`0` failures, `0` warnings** BEFORE calling `gh pr create`!
4. Create the PR via `gh pr create --repo Foundation-0/math0 --base main --head feat/hodge-grothendieck-frontier --title "..." --body-file /dev/shm/pr_body_hg_frontier.md`.
5. **Post-PR Live Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /dev/shm/pr_body_hg_frontier_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_body_hg_frontier_live.md` -> MUST pass **`0` failures, `0` warnings**!
6. Clean up `/dev/shm/wt-math0-hg-frontier` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hg-frontier`) and `/dev/shm/pr_body_hg_frontier*.md` so `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` main working tree stays untouched.
7. Write a concise `<= 20`-line ship receipt (PR URL, PR number, branch, commit SHA, file count, 3-mode R4 stdout SHA256, `SHA256SUMS.txt` status, staged+live `apros 0/0`, `PYCACHE=0`, secret scan result) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_LPI443_HG_FRONTIER_PR_RECEIPT.md`
