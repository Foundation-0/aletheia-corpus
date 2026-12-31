# Ship Verified Study Bundle PR to `Foundation-0/math0`

## Goal
Publish the verified 9-file bundle from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fmm_integral_orbit_and_tcore_rank15_obstructions/`
into `Foundation-0/math0` at path:
`studies/fmm_integral_orbit_and_tcore_rank15_obstructions/`
on branch `feat/fmm-integral-orbit-tcore-rank15-obstructions`, and open a clean public PR.

## Mandatory Skills & Rules
1. READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title/body!
2. Zero internal tracking IDs (`ASTRA-`, `SOL-`, `AUDIT-`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, etc.), zero `/home/` paths, zero model/vendor/CLI names in commit message, PR title, or PR body!
3. Work cleanly in an isolated `/dev/shm/wt-math0-fmm-tcore` clone/worktree (NEVER dirty any main working tree on disk; delete `/dev/shm/wt-math0-fmm-tcore` cleanly at the end!).
4. Check `gh pr list -R Foundation-0/math0 --state open --limit 50` first to make sure no duplicate PR already exists for `fmm_integral_orbit_and_tcore_rank15_obstructions`.

## Exact Execution Steps
1. Clone `Foundation-0/math0` (shallow `--depth 1` is fine, or `gh repo clone Foundation-0/math0 /dev/shm/wt-math0-fmm-tcore -- --depth 1`) and create branch `feat/fmm-integral-orbit-tcore-rank15-obstructions` off `main`.
2. Copy all 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/fmm_integral_orbit_and_tcore_rank15_obstructions/` to `studies/fmm_integral_orbit_and_tcore_rank15_obstructions/`.
3. Verify inside the worktree:
   - Exact 9 files (`ls -1 studies/fmm_integral_orbit_and_tcore_rank15_obstructions | wc -l` == `9`), `PYCACHE=0`.
   - `(cd studies/fmm_integral_orbit_and_tcore_rank15_obstructions && sha256sum -c SHA256SUMS.txt)` passes `8/8 OK`.
   - Run 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root studies/fmm_integral_orbit_and_tcore_rank15_obstructions --check` confirming exit 0, empty stderr, and identical stdout SHA-256 `211ecc9e8b4c56664b8d208f43e738a5013ad9957617067ee47828bc4f1d70f2`!
4. Stage, commit with a clean grounded commit message (`Add exact fast matrix multiplication integral-orbit and rank-15 core tensor obstruction study`), and push branch `feat/fmm-integral-orbit-tcore-rank15-obstructions` to `origin`.
5. Draft PR body to `/dev/shm/pr_body_fmm_tcore.md` in Raz's voice (`apros` — British spelling, plain, causally dense, zero em/en dashes, zero fluff, zero internal IDs, zero model names, zero `/home/` paths).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_fmm_tcore.md` and confirm `0` failures and `0` warnings!
6. Open PR via `gh pr create -R Foundation-0/math0 --base main --head feat/fmm-integral-orbit-tcore-rank15-obstructions --title "..." --body-file /dev/shm/pr_body_fmm_tcore.md`.
7. Fetch the LIVE PR body via `gh pr view <PR_NUM> -R Foundation-0/math0 --json body -q .body > /dev/shm/pr_live_fmm_tcore.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_live_fmm_tcore.md` confirming `0` failures and `0` warnings on the LIVE PR!
8. Clean up `/dev/shm/wt-math0-fmm-tcore`, `/dev/shm/pr_body_fmm_tcore.md`, `/dev/shm/pr_live_fmm_tcore.md`.
9. Write a concise `<= 16`-line receipt (PR URL, PR number, branch, commit SHA, 3-mode stdout SHA-256, `8/8` SHA-256 OK, staged+live `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_FMM_TCORE_PR_RECEIPT.md`
