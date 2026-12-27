# Ship Blinded-Audit-Passed Upstream PRs to openevidence/meridian and openevidence/fulcrum

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!

## Context
Both upstream PR bundles passed our independent blinded cross-family audit with **VERDICT: PASS (0 blocking defects)**:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/deliverable/upstream_prs/meridian/`
   - `01-benchmark-distances.patch`, `02-atlas-coverage.patch`, `03-novelty.patch`, `04-append-cap.patch`, `05-landmark-route.patch`, `PR_DRAFT.md`, `BASE_COMMIT`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/deliverable/upstream_prs/fulcrum/`
   - `01-mean-evidence.patch`, `PR_DRAFT.md`, `BASE_COMMIT`

## Steps (Both Repos — Clean, Surgical, Live-Verified!)
### Repo 1: `openevidence/meridian`
1. Check `gh repo view ahrazzle/meridian 2>/dev/null`; if absent, `gh repo fork openevidence/meridian --clone=false`.
2. Clone into `/tmp/ship_meridian_pr`, sync with `openevidence/meridian` `main` (verify `BASE_COMMIT` matches or patches apply cleanly on `main`), create branch `fix/benchmark-distances-atlas-coverage-and-ood`.
3. Apply all 5 patches (`git am` or `git apply` with clean individual commit messages — 5 surgical commits or matching the patch headers).
4. Run the new regression tests + upstream CPU pytest (`pytest -q`) via the appropriate venv (check `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` or system python where `pytest` + `meridian` deps passed in `pytest_results.json`) to confirm 100% pass on the exact branch HEAD!
5. Copy `meridian/PR_DRAFT.md` to `/tmp/ship_meridian_pr_body.md`; verify `verify_apros_gate.py /tmp/ship_meridian_pr_body.md --dupes --strict` returns `0/0` PASS (and confirm footer `> Automated posting by agentic team with human oversight.` is present once).
6. Push branch to `ahrazzle/meridian` (standalone `git push`), open PR against `openevidence/meridian` `main` via `gh pr create`, fetch live PR body back & verify `verify_apros_gate.py --dupes --strict` `0/0` PASS!

### Repo 2: `openevidence/fulcrum`
1. Check `gh repo view ahrazzle/fulcrum 2>/dev/null`; if absent, `gh repo fork openevidence/fulcrum --clone=false`.
2. Clone into `/tmp/ship_fulcrum_pr`, sync with `openevidence/fulcrum` `main`, create branch `fix/dependent-mean-evidence-opt-in-bound`.
3. Apply `01-mean-evidence.patch` cleanly as a single surgical commit.
4. Run upstream CPU pytest (`pytest -q`) to confirm 100% pass on the exact branch HEAD!
5. Copy `fulcrum/PR_DRAFT.md` to `/tmp/ship_fulcrum_pr_body.md`; verify `verify_apros_gate.py /tmp/ship_fulcrum_pr_body.md --dupes --strict` returns `0/0` PASS (footer present once).
6. Push branch to `ahrazzle/fulcrum` (standalone `git push`), open PR against `openevidence/fulcrum` `main` via `gh pr create`, fetch live PR body back & verify `verify_apros_gate.py --dupes --strict` `0/0` PASS!

### Receipt (`<=18` lines)
Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_openevidence_meridian/UPSTREAM_PRS_SHIP_RECEIPT.md` with BOTH Live PR URLs, commit SHAs, pytest pass counts, and live `apros 0/0` results.
