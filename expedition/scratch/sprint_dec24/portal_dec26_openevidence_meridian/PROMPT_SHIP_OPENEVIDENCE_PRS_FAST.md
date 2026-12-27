You are shipping TWO already-audited upstream bug-fix pull requests to `openevidence/meridian` and `openevidence/fulcrum` from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/deliverable/upstream_prs/`.

CRITICAL TIME RULE: The full upstream test suites (`492/354` for meridian, `234/4` for fulcrum) were ALREADY run and verified in `pytest_results.json` and independently passed blinded review (`0` blocking defects). DO NOT re-run the entire 20-minute `meridian` test suite! Run ONLY the fast targeted unit tests touched/added by our patches (`<= 30s` each) to confirm clean patch application.

First, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so you follow external writing rules strictly.

Step 1 — `openevidence/meridian`:
1. Inspect `deliverable/upstream_prs/meridian/` (`BASE_COMMIT`, `01-*.patch`..`05-*.patch`, `PR_DRAFT.md`).
2. Create a fresh temp working clone in `/tmp/ship_openevidence_meridian_fast` from `https://github.com/openevidence/meridian.git`, checkout `BASE_COMMIT` (or current `main` if `git apply --check` applies cleanly on `main`; prefer current `main` so the PR has zero merge conflicts!), create branch `fix/certified-knn-and-distance-safety`.
3. Apply `01-benchmark-distances.patch` through `05-landmark-route.patch` cleanly (check `git diff --stat`, zero untracked junk, zero unrelated edits).
4. Run ONLY the targeted unit test files added/modified by our patches (e.g., `pytest -q <modified_test_files>` using the project venv or `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest -q ...`; cap at 60s). Confirm 100% pass.
5. Fork `openevidence/meridian` if not already forked (`gh repo fork openevidence/meridian --clone=false || true`), push branch to `ahrazzle/meridian`.
6. Check `deliverable/upstream_prs/meridian/PR_DRAFT.md`: extract clean PR title and body (ensure `> Automated posting by agentic team with human oversight.` appears exactly once at bottom, zero internal IDs, zero `/home/` paths, zero em-dashes). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <body_file> --dupes --strict` and require `0 failure(s), 0 warning(s)`.
7. Check if an open PR from `ahrazzle` already exists (`gh pr list --repo openevidence/meridian --author ahrazzle`). If none exists, create the PR via `gh pr create --repo openevidence/meridian --head ahrazzle:fix/certified-knn-and-distance-safety --base main --title ... --body-file ...`.
8. Fetch back the live PR body (`gh pr view <url> --json body --jq .body > /tmp/live_meridian_pr.md`) and re-run `verify_apros_gate.py /tmp/live_meridian_pr.md --dupes --strict` -> MUST be `0/0`!

Step 2 — `openevidence/fulcrum`:
1. Repeat the exact same clean workflow in `/tmp/ship_openevidence_fulcrum_fast` for `openevidence/fulcrum` using `deliverable/upstream_prs/fulcrum/01-mean-evidence.patch` and `PR_DRAFT.md`, branch `fix/evalue-reciprocal-bound`.
2. Run ONLY the targeted test files touched/added by the patch (`<= 60s`), confirm 100% pass.
3. Fork/push to `ahrazzle/fulcrum`, verify `apros 0/0` pre-post, open PR against `openevidence/fulcrum`, read back live PR body and re-verify `apros 0/0`!

Step 3 — Clean up `/tmp/ship_openevidence_*` and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/UPSTREAM_PRS_SHIP_RECEIPT.md` (`<= 25 lines`) containing:
- Both live PR URLs, branch names, commit SHAs
- Targeted test pass counts
- Live `verify_apros_gate.py --dupes --strict` `0/0` confirmation for both PRs.
