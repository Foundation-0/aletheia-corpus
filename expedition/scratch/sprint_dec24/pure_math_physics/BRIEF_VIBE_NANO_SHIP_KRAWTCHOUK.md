# Ship Verified Study Bundle PR to `Foundation-0/math0`

## Goal
Publish the verified 9-file bundle from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/krawtchouk_zeros_exact_2adic_valuation/`
into `Foundation-0/math0` at path:
`studies/krawtchouk_zeros_exact_2adic_valuation/`
on branch `feat/krawtchouk-zeros-exact-2adic-valuation`, and open a clean public PR.

## Mandatory Skills & Rules
1. READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR title/body!
2. Zero internal tracking IDs (`ASTRA-`, `SOL-`, `AUDIT-`, `EXP-Q`, `SOP-`, `LPI-`, `CS-`, etc.), zero `/home/` paths, zero model/vendor/CLI names in commit message, PR title, or PR body!
3. Work cleanly in an isolated `/dev/shm/wt-math0-krawtchouk` clone/worktree (NEVER dirty any main working tree on disk; delete `/dev/shm/wt-math0-krawtchouk` cleanly at the end!).
4. Check `gh pr list -R Foundation-0/math0 --state open --limit 50` first to make sure no duplicate PR already exists for `krawtchouk_zeros_exact_2adic_valuation`.

## Exact Execution Steps
1. Shallow-clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 /dev/shm/wt-math0-krawtchouk -- --depth 1`) and create branch `feat/krawtchouk-zeros-exact-2adic-valuation` off `main`.
2. Copy all 9 files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/krawtchouk_zeros_exact_2adic_valuation/` to `studies/krawtchouk_zeros_exact_2adic_valuation/`.
3. Verify inside the worktree:
   - Exact 9 files (`ls -1 studies/krawtchouk_zeros_exact_2adic_valuation | wc -l` == `9`), `PYCACHE=0`.
   - `(cd studies/krawtchouk_zeros_exact_2adic_valuation && sha256sum -c SHA256SUMS.txt)` passes `8/8 OK`.
   - Run 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_bundle.py --root studies/krawtchouk_zeros_exact_2adic_valuation --check` confirming exit 0, empty stderr, and identical stdout SHA-256 prefix `dae61b438f21`!
4. Stage, commit with a clean grounded commit message (`Add exact 2-adic valuation and non-vanishing study for binary Krawtchouk coefficients`), and push branch `feat/krawtchouk-zeros-exact-2adic-valuation` to `origin`.
5. Draft PR body to `/dev/shm/pr_body_krawtchouk.md` in Raz's voice (`apros` — British spelling, plain, causally dense, zero em/en dashes, zero fluff, zero internal IDs, zero model names, zero `/home/` paths). Note both the main theorem for odd-index $\delta \ne 0$ AND the exact both-even $\delta \ge 0$ theorem extension (4,236 verified qualifying triples in the $n \le 64$ grid, zero counterexamples, plus 8 high witnesses through $n=512$ and exact offset-7 zero witnesses)!
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /dev/shm/pr_body_krawtchouk.md` and confirm `0` failures and `0` warnings!
6. Open PR via `gh pr create -R Foundation-0/math0 --base main --head feat/krawtchouk-zeros-exact-2adic-valuation --title "..." --body-file /dev/shm/pr_body_krawtchouk.md`.
7. Fetch the LIVE PR body via `gh pr view <PR_NUM> -R Foundation-0/math0 --json body -q .body > /dev/shm/pr_live_krawtchouk.md` and run `verify_apros_gate.py --dupes --strict /dev/shm/pr_live_krawtchouk.md` confirming `0` failures and `0` warnings on the LIVE PR!
8. Clean up `/dev/shm/wt-math0-krawtchouk`, `/dev/shm/pr_body_krawtchouk.md`, `/dev/shm/pr_live_krawtchouk.md`.
9. Write a concise `<= 16`-line receipt (PR URL, PR number, branch, commit SHA, 3-mode stdout SHA-256, `8/8` SHA-256 OK, staged+live `apros 0/0`, `PYCACHE=0`) to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KRAWTCHOUK_2ADIC_PR_RECEIPT.md`
