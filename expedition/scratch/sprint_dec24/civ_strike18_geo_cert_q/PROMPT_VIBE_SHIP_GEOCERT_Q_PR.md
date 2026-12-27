# Ship GeoCert-Q PR to `[REDACTED_SECRET:private_org_ref]` (`studies/geo-cert-q/`)

You are shipping the verified, sealed **GeoCert-Q** deliverable (`VERDICT: PASS`, `1,676,401` exact checks, `281/281` pinned & unpinned mutation kills, `12/12` `SHA256SUMS`) as a clean, CI-green PR to `[REDACTED_SECRET:private_org_ref]`.

## Strict Rules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY PR title/body or editing ANY markdown file.
2. NEVER include internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Strike`, `Round`, `Wave`), `/home/` paths, model/vendor names, or em-dashes (`—`) anywhere in committed files or PR text.
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) on `README.md`, `FINDINGS.md`, `METHODS.md`, and the PR body file BEFORE pushing/opening the PR, AND re-verify the LIVE PR body after `gh pr create`!
4. Include the exact once-per-thread footer at the bottom of the PR body:
   `> Automated posting by agentic team with human oversight.`
5. Run `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`) — leave ZERO `__pycache__` directories in the repo!

## Exact Steps
1. Locate or clone/sync a clean working tree of `[REDACTED_SECRET:private_org_ref]` (check existing checkouts under `/tmp/definition_pr*` or create a fresh shallow clone at `/tmp/definition_pr_geo_cert_q` via `gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/definition_pr_geo_cert_q`).
2. Fetch `origin/main` and inspect how recent PRs (`#34` `studies/aero-cert-q`, `#35` `studies/smr-cert-q`) are structured AND how `.github/workflows/` wires each study into CI (check whether `studies/geo-cert-q` needs an explicit workflow matrix entry).
3. Create branch `study/geo-cert-q` from `origin/main`.
4. Copy the verified deliverable from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike18_geo_cert_q/deliverable/` into `studies/geo-cert-q/` (making sure ZERO `__pycache__` or `.pyc` files are copied).
5. Wire `studies/geo-cert-q` cleanly into the repo's CI workflow (matching `#34`/`#35` conventions) and root README index if `#34`/`#35` updated it.
6. Inside `studies/geo-cert-q/`, run:
   - `sha256sum -c SHA256SUMS` (must pass `12/12`),
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_all.py` (must exit `0` cleanly with zero `__pycache__` left behind),
   - `verify_apros_gate.py` (`--dupes --strict`, `0/0`) on `README.md`, `FINDINGS.md`, and `METHODS.md` (if any file fails, fix ONLY the wording issue minimally, re-seal `SHA256SUMS`, and re-run `run_all.py`!).
7. Draft `/tmp/geo_cert_q_pr_body.md` in Raz's crisp, concrete, plain-spoken technical voice (zero hype, exact rational results from `FINDINGS.md`, honest model scope boundaries, reproduction command, and the once-per-thread footer). Run `verify_apros_gate.py /tmp/geo_cert_q_pr_body.md --dupes --strict` until `0/0` PASS!
8. Commit cleanly (`git status` clean, zero untracked junk), push branch `study/geo-cert-q` to `origin`, and open the PR with `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/geo-cert-q --title "..." --body-file /tmp/geo_cert_q_pr_body.md`.
9. Verify live PR body (`gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > /tmp/live_pr_body.md && python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_pr_body.md --dupes --strict`), AND wait for GitHub Actions CI (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` or bounded poll) until ALL checks pass! If CI fails, diagnose and fix cleanly.
10. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike18_geo_cert_q/PR_SHIP_RECEIPT.md` (`<= 25` lines) with PR URL, PR number, head SHA, CI check summary, `SHA256SUMS` count, and live `apros 0/0` confirmation, then clean up `/tmp/definition_pr_geo_cert_q`.
