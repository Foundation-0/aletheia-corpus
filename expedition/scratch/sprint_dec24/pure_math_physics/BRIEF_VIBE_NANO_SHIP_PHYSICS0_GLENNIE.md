# Ship Verified Study Bundle PR to `Foundation-0/physics0`

## Goal
Publish the verified 9-file bundle from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_octonionic_jordan_glennie_slot/`
into `Foundation-0/physics0` at path:
`studies/octonionic_jordan_glennie_mixing_slot/`
on branch `feat/octonionic-jordan-glennie-mixing-slot`, and open a clean public PR.

## Mandatory Skills & Rules
1. READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title/body!
2. Zero internal tracking IDs (`ASTRA-`, `SOL-`, `AUDIT-`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, etc.), zero `/home/` paths, zero model/vendor/CLI names in commit message, PR title, or PR body!
3. Work cleanly in an isolated `/dev/shm/wt-physics0-glennie` shallow clone (NEVER dirty any main working tree on disk; delete `/dev/shm/wt-physics0-glennie` cleanly at the end!).
4. Check `gh pr list -R Foundation-0/physics0 --state open --limit 50` first to confirm no duplicate PR exists for `octonionic_jordan_glennie_mixing_slot`.

## Exact Execution Steps
1. Shallow-clone `Foundation-0/physics0` (`gh repo clone Foundation-0/physics0 /dev/shm/wt-physics0-glennie -- --depth 1`) and create branch `feat/octonionic-jordan-glennie-mixing-slot` off `main`.
2. Copy all 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/physics0_octonionic_jordan_glennie_slot/` to `studies/octonionic_jordan_glennie_mixing_slot/`.
3. Verify inside the worktree:
   - Exact 9 files (`ls -1 studies/octonionic_jordan_glennie_mixing_slot | wc -l` == `9`), `PYCACHE=0`.
   - `(cd studies/octonionic_jordan_glennie_mixing_slot && sha256sum -c SHA256SUMS.txt)` passes `8/8 OK`.
   - Run 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root studies/octonionic_jordan_glennie_mixing_slot` confirming exit 0, empty stderr, and identical stdout SHA-256 prefix `8a8f24b6530c`!
4. Stage, commit with a clean grounded commit message (`Add exact octonionic Albert-algebra Glennie mixing-slot invariant study`), and push branch `feat/octonionic-jordan-glennie-mixing-slot` to `origin`.
5. Draft PR body to `/dev/shm/pr_body_physics0_glennie.md` in Raz's voice (`apros` — British spelling, plain, causally dense, zero em/en dashes, zero fluff, zero internal IDs, zero model names, zero `/home/` paths). Mention the exact 14-variable mixing-slot polynomial $Q = 2a^2bcd(de+cf)(h_4^2+h_5^2+h_6^2+h_7^2)$, vanishing of all quaternionic terms, double cubic-deficit sum-of-squares proof of the sharp bound $|Q| \le 4/27$ (verified symbolically as exact polynomial identities in both engines), 6 exact $\mathbb{Q}(\sqrt{2},\sqrt{3})$ equality witnesses, 27 rational off-slice witnesses, 3,654 Jordan polarization checks, 42/42 paired semantic mutations, 24 dynamic crash controls (`crash_as_kill=0`), and 160 guard rejections!
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_physics0_glennie.md` and confirm `0` failures and `0` warnings!
6. Open PR via `gh pr create -R Foundation-0/physics0 --base main --head feat/octonionic-jordan-glennie-mixing-slot --title "..." --body-file /dev/shm/pr_body_physics0_glennie.md`.
7. Fetch the LIVE PR body via `gh pr view <PR_NUM> -R Foundation-0/physics0 --json body -q .body > /dev/shm/pr_live_physics0_glennie.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_live_physics0_glennie.md` confirming `0` failures and `0` warnings on the LIVE PR!
8. Clean up `/dev/shm/wt-physics0-glennie`, `/dev/shm/pr_body_physics0_glennie.md`, `/dev/shm/pr_live_physics0_glennie.md`.
9. Write a concise `<= 16`-line receipt (PR URL, PR number, branch, commit SHA, 3-mode stdout SHA-256, `8/8` SHA-256 OK, staged+live `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_PHYSICS0_GLENNIE_PR_RECEIPT.md`
