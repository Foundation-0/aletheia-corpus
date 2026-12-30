# Ship Verified Upstream PR to `ProjectDXAI/math`

All 6 gates passed independent blinded cross-family audit (`BLINDED_AUDIT_PROJECTDXAI_MATH.md`: `# VERDICT: PASS`, MIT code + CC BY 4.0 docs). Standing PI approval (`LPI-416`) covers verified 3rd-party PRs.

Inputs (DO NOT modify `repo_math` or `patch.diff`):
- Patch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/patch.diff` (expected SHA-256 `86464376b868e02a106f97f6113a1b341c6ae214b673544c434f381cca064379`)
- PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md`
- PR title: `Wire Paper XL into verifiers, CI and docs; use relative receipt path`

## Exact Steps
1. Verify `patch.diff` SHA-256 equals `86464376b868e02a106f97f6113a1b341c6ae214b673544c434f381cca064379`.
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md` and confirm exit 0 (`0 failure(s), 0 warning(s)`) and zero em dashes / host paths / `HOST_RESOURCE_GUARD` / internal IDs.
3. Check if `ProjectDXAI/math` already has an open PR addressing Paper XL wiring (`gh pr list --repo ProjectDXAI/math --state open --limit 20`) — abort cleanly with `STATUS: ALREADY_ADDRESSED` if a duplicate PR exists.
4. Check if fork `ahrazzle/math` already exists (`gh repo view ahrazzle/math --json nameWithOwner,parent` — if an unrelated `ahrazzle/math` exists, use `--fork-name projectdxai-math` when forking!). Fork `ProjectDXAI/math` under `ahrazzle` cleanly (`gh repo fork ProjectDXAI/math --clone=false ...`).
5. Clone the fork into task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/ship_work/math` (NEVER `/tmp`), add upstream `https://github.com/ProjectDXAI/math.git`, fetch `upstream/main`, verify upstream HEAD (if `upstream/main` moved ahead of `606354db`, verify `git apply --check patch.diff` still applies cleanly on latest `upstream/main` — if it conflicts, abort cleanly without forcing!).
6. Create branch `wire-paper-xl-and-relative-receipt` from `upstream/main`, apply `patch.diff`, verify `git diff --stat` shows ONLY the 7 expected files, verify zero `/home/` or `/Users/` paths in `git diff`, commit with:
   - `GIT_AUTHOR_NAME="shahid arifuddin"` `GIT_AUTHOR_EMAIL="shahid@askaconsult.com"`
   - `GIT_COMMITTER_NAME="shahid arifuddin"` `GIT_COMMITTER_EMAIL="shahid@askaconsult.com"`
   - Commit message: `Wire Paper XL into verifiers, CI and docs; use relative receipt path` (ZERO `Co-Authored-By`!)
7. Push branch to fork `origin` (`git push -u origin wire-paper-xl-and-relative-receipt`) and open PR against `ProjectDXAI/math` `main`:
   `gh pr create --repo ProjectDXAI/math --base main --head ahrazzle:wire-paper-xl-and-relative-receipt --title "Wire Paper XL into verifiers, CI and docs; use relative receipt path" --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/pr_prep/pr_body.md`
8. Re-fetch the live PR body (`gh pr view <URL> --json body --jq .body > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/live_pr_body.md`) and run `verify_apros_gate.py --dupes --strict` on `live_pr_body.md` -> confirm exit 0 (`0/0`).
9. Delete `ship_work/` completely (`rm -rf [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/ship_work`).
10. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (§J `ProjectDXAI/math` row) with the live PR URL, commit SHA, and `SHIPPED` status!

## Output
Write a concise receipt (`<= 20 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/SHIP_PROJECTDXAI_MATH_PR_RECEIPT.md`
containing `# STATUS: SHIPPED` (or `BLOCKED` / `ALREADY_ADDRESSED`), live PR URL, pushed commit SHA, fork repo name, `apros` score on live PR body (`0/0`), `ship_work` removed, and `UPSTREAM_PR_QUEUE.md` updated.
