# Ship Verified Bundle to `Foundation-0/math0` PR (`studies/flag_algebras_g3_diamond_stability/`)

## Source Bundle (Read-Only Source — Do NOT Modify Source Files!)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/flag_algebras_g3_diamond_stability/`
(Contains 9 sealed files; `8/8` SHA-256 verified, 3-mode + RO PASS `95c18b0ae0d3`, `apros 0/0`, `PYCACHE=0`.)

## Strict Execution Steps
1. **Isolated Worktree in `/dev/shm` (NEVER touch the main working tree at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0`!):**
   - Clean any stale `/dev/shm/wt-math0-flag-g3`: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-flag-g3 2>/dev/null || rm -rf /dev/shm/wt-math0-flag-g3`
   - Fetch latest `origin/main`: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 fetch origin main`
   - Create isolated worktree on new branch `feat/flag-algebras-g3-diamond-stability`:
     `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree add -B feat/flag-algebras-g3-diamond-stability /dev/shm/wt-math0-flag-g3 origin/main`
2. **Copy Bundle & Verify Inside Worktree:**
   - Create `/dev/shm/wt-math0-flag-g3/studies/flag_algebras_g3_diamond_stability/` and copy ONLY the 9 files:
     `README.md`, `MANUSCRIPT.md`, `verify_flag_diamond.py`, `independent_oracle.py`, `mutate_flag_diamond.py`, `verify_bundle.py`, `CERTIFICATES.json`, `BUNDLE_RECEIPT.json`, `SHA256SUMS.txt`
   - Inside `/dev/shm/wt-math0-flag-g3/studies/flag_algebras_g3_diamond_stability/`, run:
     - `sha256sum -c SHA256SUMS.txt` (MUST be `8/8` OK)
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_bundle.py --check > /dev/shm/flag_ship_m1.out 2> /dev/shm/flag_ship_m1.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_bundle.py --check > /dev/shm/flag_ship_m2.out 2> /dev/shm/flag_ship_m2.err`
     - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_bundle.py --check > /dev/shm/flag_ship_m3.out 2> /dev/shm/flag_ship_m3.err`
     - Confirm ALL 3 exit `0`, identical stdout SHA-256 (`95c18b0ae0d3...`), empty stderr, `sha256sum -c SHA256SUMS.txt` still `8/8` OK, and remove `/dev/shm/flag_ship_m*.{out,err}`.
     - Confirm `find . -name '__pycache__' -o -name '*.pyc' | wc -l` == `0`.
     - Confirm zero `/home/` paths and zero internal tracking IDs across all 9 files.
3. **Read `apros`, `README.md`, and `MANUSCRIPT.md` Before Drafting PR:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND read `README.md` and `MANUSCRIPT.md` inside `studies/flag_algebras_g3_diamond_stability/` so EVERY number, fraction, tournament count, and claim in the PR title and body is 100% grounded!
   - Ground the PR title and body strictly in `README.md` and `MANUSCRIPT.md` (exact diamond-stability penalty `66534694309/829440000000 > 2/25` across all `456` canonical 7-tournaments, `5,040` relabelings each, `2,097,152` words, `16` PSD flag matrices, sole extremal minimizer `34961`, independent zero-shared-code exact-arithmetic oracle, paired pure-math mutations + per-engine certificate tampers including zero-pivot cross-term + crash controls with `crash_as_kill=0`, hardened AST exactness scanner + controls, 3-mode byte-identical stdout parity, `0444/0555` RO copy pass, `8/8` SHA-256).
   - Zero internal tracking IDs (`ASTRA`, `SOL-`, `OPUS`, `LPI`, `SOP`, `AUDIT`, `Track S`, `R4`, `P0`/`P1`/`P2`), zero model/CLI names, zero em/en dashes (`—`/`–`) or spaced `--`, zero host paths!
4. **Commit, Push, Open PR & Verify Live `apros 0/0`:**
   - Commit inside `/dev/shm/wt-math0-flag-g3` with a clean grounded commit message.
   - Push branch `feat/flag-algebras-g3-diamond-stability` to `origin`.
   - Draft PR body to `/dev/shm/pr_flag_g3_body.md`.
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_flag_g3_body.md` -> MUST pass `0` failures, `0` warnings!
   - Open PR: `gh pr create --repo Foundation-0/math0 --base main --head feat/flag-algebras-g3-diamond-stability --title "..." --body-file /dev/shm/pr_flag_g3_body.md`
   - Fetch LIVE PR body: `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > /dev/shm/pr_flag_g3_live.md`
   - Run `verify_apros_gate.py --dupes --strict /dev/shm/pr_flag_g3_live.md` -> MUST pass `0` failures, `0` warnings! (If not, edit via `gh pr edit` until `0/0`.)
5. **Cleanup & Receipt:**
   - Remove the temporary worktree: `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0 worktree remove --force /dev/shm/wt-math0-flag-g3` and remove `/dev/shm/pr_flag_g3_*.md`.
   - Write a concise `<= 18`-line receipt (PR URL, branch, commit SHA, file count, 3-mode stdout SHA-256, `8/8` SHA-256, staged+live `apros 0/0`, `PYCACHE=0`) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_FLAG_G3_DIAMOND_PR_RECEIPT.md`
