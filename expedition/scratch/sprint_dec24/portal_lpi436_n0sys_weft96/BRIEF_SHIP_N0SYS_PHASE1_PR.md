# Ship Verified Bundle: `Foundation-0/n0sys` Phase 0 + Phase 1 Hardened R4 PR

## Read First (MANDATORY)
1. External writing rules (`SOP-24` — follow strictly on PR title & body):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. Verified bundle directory to ship verbatim (`33` verified files + `SHA256SUMS.txt` = `34` files, 3-mode R4 PASS stdout SHA `4719f170410ebde94fa5cf7978340577b37802c15b8bb8f55aaf56a39e2c09e2`, 156 checks, 201 mutants killed including 90 implementation mutants, `apros 0/0` on all 6 `.md` files, `PYCACHE=0`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`
   Read `README.md`, `PHASE1_REPORT.md`, and the top 50 lines of `INTERFACE_CONTRACT.md` so the PR description accurately states every verified control, exact counts, and explicit open scope (e.g., matched-budget discovery experiment remains Phase 2).

## Target Repository & Isolation
- Remote repository: `Foundation-0/n0sys` (`main` currently has only the initial `README.md`; earlier draft PRs `#2` and `#3` exist on older branches — do NOT modify or force-push `#2` or `#3` and do NOT close them!).
- Clone `Foundation-0/n0sys` cleanly into a disposable directory `/dev/shm/wt-n0sys-phase1-hardened` via `gh repo clone Foundation-0/n0sys /dev/shm/wt-n0sys-phase1-hardened` (remove any pre-existing `/dev/shm/wt-n0sys-phase1-hardened` first).
- Inside `/dev/shm/wt-n0sys-phase1-hardened`:
  - Verify `origin/main` is clean and branch `feat/phase1-hardened-r4` does not already exist on origin.
  - Create branch `git checkout -b feat/phase1-hardened-r4 origin/main`.
  - Copy ALL `34` files (`docs/`, `fixtures/`, `n0sys/`, `scripts/`, `INTERFACE_CONTRACT.md`, `PHASE1_REPORT.md`, `R4_RECEIPT.json`, `README.md`, `run_r4.py`, `SHA256SUMS.txt`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/` into the root of `/dev/shm/wt-n0sys-phase1-hardened/` (preserving exact bytes, excluding any `__pycache__`/`*.pyc`).

## Pre-Push Verification (Inside `/dev/shm/wt-n0sys-phase1-hardened/`)
Under `PYTHONDONTWRITEBYTECODE=1`:
1. `sha256sum -c SHA256SUMS.txt` -> 100% OK (`33/33` verified files).
2. Run 3-mode R4 check:
   - `python3 -I -B run_r4.py --check`
   - `python3 -I -O -B run_r4.py --check`
   - `python3 -I -B -W error run_r4.py --check`
   Verify ALL THREE exit 0, empty stderr, byte-identical stdout matching SHA-256 `4719f170410ebde94fa5cf7978340577b37802c15b8bb8f55aaf56a39e2c09e2`.
3. Verify `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
4. Verify `apros` gate on ALL 6 `.md` files:
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md INTERFACE_CONTRACT.md PHASE1_REPORT.md docs/*.md` -> `0` failures, `0` warnings.
5. Inspect staged diff for ANY secrets, `/home/` paths, or internal tracking IDs (`LPI-`, `ASTRA-`, `OPUS-`, `VIBE-`, `SOL-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`) outside intentional scanner regex test fixtures.

## Commit, Push, & Open PR
1. Stage all `34` files, commit with a clean technical message (zero internal IDs, zero model/vendor/agent names, zero em/en dashes), push `feat/phase1-hardened-r4` to `origin`.
2. Draft the PR body to `/dev/shm/pr_body_n0sys_phase1.md` in crisp, honest British/Raz prose per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Reference `#1` (architecture issue) and note cleanly that this unified Phase 0 + Phase 1 package supersedes the earlier draft PRs `#2` and `#3` with hardened adjudication, exact verification, and full mutation coverage.
   - Zero em/en dashes or spaced `--`, zero internal IDs, zero model/vendor/agent names, zero `/home/` paths, zero `@`-mentions.
   - State exact counts (`156` checks: `67` Phase 0, `62` Phase 1, `27` independent; `201` mutants killed including `90` implementation mutants; `33/33` SHA256SUMS; Python 3.11+ stdlib only) and honestly separate implemented synthetic controls (`F1-F7`) from the open Phase 2 matched-budget discovery experiment.
3. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_n0sys_phase1.md` -> MUST exit 0 with **`0` failures, `0` warnings** BEFORE calling `gh pr create`!
4. Create the PR via `gh pr create --repo Foundation-0/n0sys --base main --head feat/phase1-hardened-r4 --title "..." --body-file /dev/shm/pr_body_n0sys_phase1.md`.
5. **Post-PR Live Verification:** Fetch the live PR body via `gh pr view <num> --repo Foundation-0/n0sys --json body --jq .body > /dev/shm/pr_body_n0sys_phase1_live.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_body_n0sys_phase1_live.md` -> MUST pass **`0` failures, `0` warnings**!
6. Clean up `/dev/shm/wt-n0sys-phase1-hardened` and `/dev/shm/pr_body_n0sys_phase1*.md`.
7. Write a concise `<= 20`-line ship receipt (PR URL, PR number, branch, commit SHA, file count, 3-mode R4 stdout SHA256, `SHA256SUMS.txt` `33/33`, staged+live `apros 0/0`, `PYCACHE=0`, secret scan result) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SHIP_N0SYS_PHASE1_PR_RECEIPT.md`
