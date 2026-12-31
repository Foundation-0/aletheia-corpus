# Ship Verified Bundle to `Foundation-0/math0` PR (`studies/huang_rao_and_kneser_poulsen_repairs/`)

## Source Bundle (Read-Only Source — Do NOT Modify Source Files!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/huang_rao_and_kneser_poulsen_repairs/`
(Contains 9 sealed files; `8/8` SHA-256 verified, 3-mode + RO PASS `ee3960248680`, `apros 0/0`, `PYCACHE=0`.)

## Strict Execution Steps
1. **Isolated Worktree in `/dev/shm` (NEVER touch the main working tree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!):**
   - Clean any stale `/dev/shm/wt-math0-hr-kp`: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hr-kp 2>/dev/null || rm -rf /dev/shm/wt-math0-hr-kp`
   - Fetch latest `origin/main`: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`
   - Create isolated worktree on new branch `feat/huang-rao-kneser-poulsen-repairs`:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -B feat/huang-rao-kneser-poulsen-repairs /dev/shm/wt-math0-hr-kp origin/main`
2. **Copy Bundle & Verify Inside Worktree:**
   - Create `/dev/shm/wt-math0-hr-kp/studies/huang_rao_and_kneser_poulsen_repairs/` and copy ONLY the 9 files:
     `README.md`, `MANUSCRIPT.md`, `verify_repairs.py`, `independent_oracle.py`, `mutate_repairs.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
   - Inside `/dev/shm/wt-math0-hr-kp/studies/huang_rao_and_kneser_poulsen_repairs/`, run:
     - `sha256sum -c SHA256SUMS.txt` (MUST be `8/8` OK)
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/hrkp_ship_m1.out 2> /dev/shm/hrkp_ship_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/hrkp_ship_m2.out 2> /dev/shm/hrkp_ship_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/hrkp_ship_m3.out 2> /dev/shm/hrkp_ship_m3.err`
     - Confirm ALL 3 exit `0`, identical stdout SHA-256 (`ee3960248680...`), empty stderr, `sha256sum -c SHA256SUMS.txt` still `8/8` OK, and remove `/dev/shm/hrkp_ship_m*.{out,err}`.
     - Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. **Read `apros`, `README.md`, and `MANUSCRIPT.md` Before Drafting PR:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside `studies/huang_rao_and_kneser_poulsen_repairs/` so EVERY theorem, counterexample, repair, and verification count in the PR title and body is 100% grounded strictly in those files!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md` (Part I: tetrahedron counterexample to the Helly-type triple inference and repaired sharp threshold at `n >= 8` without saturation via the seven-cover equality and exhaustive link analysis; Part II: explicit counterexamples to the pairwise-distance-contraction converse and wall-atom monotonicity claim in Kneser–Poulsen, plus the repaired residual-dimension and cyclic ownership polynomial proof; independent zero-shared-code exact-arithmetic oracle, `32` semantic mutants (`16` pairs) + `16` certificate tampers (`32` rejections) + `12` crash controls (`crash_as_kill=0`) + `36` AST exactness controls, 3-mode byte-identical stdout parity, `8/8` SHA-256).
   - Zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`, unexplained `C1`), zero model/CLI names, zero em/en dashes (`—`/`–`) or spaced `--`, zero host paths!
4. **Commit, Push, Open PR & Verify Live `apros 0/0`:**
   - Commit inside `/dev/shm/wt-math0-hr-kp` with a clean grounded commit message.
   - Push branch `feat/huang-rao-kneser-poulsen-repairs` to `origin`.
   - Draft PR body to `/dev/shm/pr_hrkp_body.md`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_hrkp_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/huang-rao-kneser-poulsen-repairs --title "..." --body-file /dev/shm/pr_hrkp_body.md`
   - Fetch LIVE PR body: `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_hrkp_live.md`
   - Run `verify_apros_gate.py --dupes --strict /dev/shm/pr_hrkp_live.md` -> MUST pass `0` failures, `0` warnings! (If not, edit via `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-hr-kp` and remove `/dev/shm/pr_hrkp_*.md`.
   - Write a concise `<= 18`-line receipt (PR URL, branch, commit SHA, file count, 3-mode stdout SHA-256, `8/8` SHA-256, staged+live `apros 0/0`, `PYCACHE=0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_HR_KP_REPAIRS_PR_RECEIPT.md`
