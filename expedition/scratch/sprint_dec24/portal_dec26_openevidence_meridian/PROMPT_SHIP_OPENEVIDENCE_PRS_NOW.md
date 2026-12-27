Ship our TWO ALREADY-TESTED AND BLINDED-AUDIT-PASSED upstream pull requests to `openevidence/meridian` and `openevidence/fulcrum` cleanly and quickly (target < 90 seconds!).

CRITICAL: DO NOT install packages, DO NOT create virtualenvs, and DO NOT re-run `pytest` (both full pytest suites `492/354` and `234/4` were ALREADY executed in `deliverable/upstream_prs/{meridian,fulcrum}/pytest_results.json` and independently passed blinded review with `0` blocking defects!). Run ONLY `git diff --check` and `python3 -I -B -m py_compile` on modified `.py` files!

First, read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly to confirm external writing rules.

### PR 1: `openevidence/meridian`
1. Clean `/tmp/ship_meridian_final` and fresh-clone `https://github.com/openevidence/meridian.git` (`--depth=50`), verify `BASE_COMMIT` matches or applies cleanly to `main`.
2. Create branch `fix/certified-knn-and-distance-safety`.
3. Apply `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/deliverable/upstream_prs/meridian/01-benchmark-distances.patch` through `05-landmark-route.patch` with `git apply --index --whitespace=error`.
4. Verify `git diff --cached --stat`, `git diff --cached --check`, and `python3 -I -B -m py_compile` on every modified `.py` file (`0` errors).
5. Commit cleanly (single clean commit summarizing the certified distance/shell/coverage/cap fixes, NO AI trailers or internal IDs).
6. Ensure fork `ahrazzle/meridian` exists (`gh repo fork openevidence/meridian --clone=false || true`), add remote `fork https://github.com/ahrazzle/meridian.git`, push `-u fork fix/certified-knn-and-distance-safety` (or `--force-with-lease` if stale branch exists).
7. Read `deliverable/upstream_prs/meridian/PR_DRAFT.md`, extract title and body to `/tmp/meridian_body.md`, verify `> Automated posting by agentic team with human oversight.` appears exactly once at bottom, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/meridian_body.md --dupes --strict` -> MUST be `0/0`.
8. Check `gh pr list --repo openevidence/meridian --author ahrazzle`. If none exists, create PR via `gh pr create --repo openevidence/meridian --head ahrazzle:fix/certified-knn-and-distance-safety --base main --title "<title>" --body-file /tmp/meridian_body.md`.
9. Read back the live PR body (`gh pr view <url> --json body --jq .body > /tmp/meridian_live.md`) and verify `verify_apros_gate.py /tmp/meridian_live.md --dupes --strict` is `0/0`!

### PR 2: `openevidence/fulcrum`
1. Clean `/tmp/ship_fulcrum_final` and fresh-clone `https://github.com/openevidence/fulcrum.git` (`--depth=50`).
2. Create branch `fix/evalue-reciprocal-bound`.
3. Apply `deliverable/upstream_prs/fulcrum/01-mean-evidence.patch` with `git apply --index --whitespace=error`.
4. Verify `git diff --cached --stat`, `git diff --cached --check`, and `python3 -I -B -m py_compile` on modified `.py` files.
5. Commit cleanly, ensure fork `ahrazzle/fulcrum` exists, push branch `fix/evalue-reciprocal-bound`.
6. Extract title and body from `deliverable/upstream_prs/fulcrum/PR_DRAFT.md` to `/tmp/fulcrum_body.md`, verify `apros 0/0` + single footer.
7. Check `gh pr list --repo openevidence/fulcrum --author ahrazzle`, open PR via `gh pr create --repo openevidence/fulcrum --head ahrazzle:fix/evalue-reciprocal-bound --base main --title "<title>" --body-file /tmp/fulcrum_body.md`.
8. Read back live PR body and re-verify `verify_apros_gate.py /tmp/fulcrum_live.md --dupes --strict` is `0/0`!

### Cleanup & Receipt
- Clean up `/tmp/ship_*`, `/tmp/venv_meridian`, `/tmp/*_body.md`, `/tmp/*_live.md`.
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/UPSTREAM_PRS_SHIP_RECEIPT.md` (`<= 25 lines`) with both live PR URLs, commit SHAs, `py_compile` + `git diff --check` status, and live `apros 0/0` confirmation.
