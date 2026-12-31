# Ship Verified Study Bundle PR to `Foundation-0/math0`

## Goal
Publish the verified 9-file bundle from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_turan_h04_h06_exact_bounds/`
into `Foundation-0/math0` at path:
`studies/hypergraph_turan_h04_h06_exact_bounds/`
on branch `feat/hypergraph-turan-h04-h06-exact-bounds`, and open a clean public PR.

## Mandatory Skills & Rules
1. READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title/body!
2. Zero internal tracking IDs (`ASTRA-`, `SOL-`, `AUDIT-`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, etc.), zero `/home/` paths, zero model/vendor/CLI names in commit message, PR title, or PR body!
3. Work cleanly in an isolated `/dev/shm/wt-math0-hypergraph-turan` shallow clone (NEVER dirty any main working tree on disk; delete `/dev/shm/wt-math0-hypergraph-turan` cleanly at the end!).
4. Check `gh pr list -R Foundation-0/math0 --state open --limit 50` first to confirm no duplicate PR exists for `hypergraph_turan_h04_h06_exact_bounds`.

## Exact Execution Steps
1. Shallow-clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 /dev/shm/wt-math0-hypergraph-turan -- --depth 1`) and create branch `feat/hypergraph-turan-h04-h06-exact-bounds` off `main`.
2. Copy all 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hypergraph_turan_h04_h06_exact_bounds/` to `studies/hypergraph_turan_h04_h06_exact_bounds/`.
3. Verify inside the worktree:
   - Exact 9 files (`ls -1 studies/hypergraph_turan_h04_h06_exact_bounds | wc -l` == `9`), `PYCACHE=0`.
   - `(cd studies/hypergraph_turan_h04_h06_exact_bounds && sha256sum -c SHA256SUMS.txt)` passes `8/8 OK`.
   - Run 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root studies/hypergraph_turan_h04_h06_exact_bounds --check` confirming exit 0, empty stderr, and identical stdout SHA-256 prefix `d3effaf886b7`!
4. Stage, commit with a clean grounded commit message (`Add exact finite and recursive 3-uniform hypergraph Turan bounds study`), and push branch `feat/hypergraph-turan-h04-h06-exact-bounds` to `origin`.
5. Draft PR body to `/dev/shm/pr_body_hypergraph_turan.md` in Raz's voice (`apros` — British spelling, plain, causally dense, zero em/en dashes, zero fluff, zero internal IDs, zero model names, zero `/home/` paths). Cover both exact results cleanly: (i) the finite upper bound $\lfloor n^2(n-1)/18 \rfloor$ (limiting density $\le 1/3$) for 3-graphs forbidding three edges on four vertices ($K_4^{(3)-}$), and (ii) the exact recursive $AAB$ construction avoiding the tight 5-cycle $C_5^{(3)}$ with optimal limiting density $2\sqrt{3} - 3$ at weight $(\sqrt{3}-1)/2$ verified via exact quadratic-field arithmetic and 12 Pell convergents, plus `52/52` paired semantic mutations, `38` certificate rejections across `19` altered cases, `24` crash controls (`crash_as_kill=0`), `93` AST + `54` guard controls, and byte-identical 3-mode + read-only verification!
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_hypergraph_turan.md` and confirm `0` failures and `0` warnings!
6. Open PR via `gh pr create -R Foundation-0/math0 --base main --head feat/hypergraph-turan-h04-h06-exact-bounds --title "..." --body-file /dev/shm/pr_body_hypergraph_turan.md`.
7. Fetch the LIVE PR body via `gh pr view <PR_NUM> -R Foundation-0/math0 --json body -q .body > /dev/shm/pr_live_hypergraph_turan.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_live_hypergraph_turan.md` confirming `0` failures and `0` warnings on the LIVE PR!
8. Clean up `/dev/shm/wt-math0-hypergraph-turan`, `/dev/shm/pr_body_hypergraph_turan.md`, `/dev/shm/pr_live_hypergraph_turan.md`.
9. Write a concise `<= 16`-line receipt (PR URL, PR number, branch, commit SHA, 3-mode stdout SHA-256, `8/8` SHA-256 OK, staged+live `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_HYPERGRAPH_TURAN_PR_RECEIPT.md`
