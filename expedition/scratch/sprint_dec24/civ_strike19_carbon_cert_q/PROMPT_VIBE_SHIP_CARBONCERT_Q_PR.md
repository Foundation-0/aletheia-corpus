# Ship CarbonCert-Q PR to `[REDACTED_SECRET:private_org_ref]` (`studies/carbon-cert-q/`)

You are shipping the verified, sealed **CarbonCert-Q** deliverable (`VERDICT: PASS`, `4/4` accepted, `39,093` continuous-time steps, `3,000` thermodynamic design boxes, `501/501` pinned & unpinned mutation kills, `16/16` verifier fault controls, `11/11` `SHA256SUMS`) as a clean, CI-green PR to `[REDACTED_SECRET:private_org_ref]`.

## Strict Rules
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY PR title/body or editing ANY markdown file.
2. NEVER include internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Strike`, `Round`, `Wave`), `/home/` paths, model/vendor names, or em-dashes (`—`) anywhere in committed files or PR text.
3. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS) on `README.md`, `FINDINGS.md`, and the PR body file BEFORE pushing/opening the PR, AND re-verify the LIVE PR body after `gh pr create`!
4. Include the exact once-per-thread footer at the bottom of the PR body:
   `> Automated posting by agentic team with human oversight.`
5. Run `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` (`python3 -I -B`) — leave ZERO `__pycache__` directories in the repo!

## Exact Steps
1. Create a fresh shallow clone at `/tmp/definition_pr_carbon_cert_q` via `gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/definition_pr_carbon_cert_q`.
2. Fetch `origin/main` and inspect how PR `#36` (`studies/geo-cert-q`) and `.github/workflows/` wire each study into CI.
3. Create branch `study/carbon-cert-q` from `origin/main`.
4. Copy the verified deliverable from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/deliverable/` into `studies/carbon-cert-q/` (zero `__pycache__` or `.pyc` files).
5. Wire `studies/carbon-cert-q` cleanly into `.github/workflows/` (matching `#36`'s matrix workflow pattern).
6. Inside `studies/carbon-cert-q/`, run `sha256sum -c SHA256SUMS` (`11/11`), `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_all.py` (exit `0`), and `verify_apros_gate.py --dupes --strict` (`0/0`) on `README.md` and `FINDINGS.md`.
7. Draft `/tmp/carbon_cert_q_pr_body.md` in Raz's crisp, plain-spoken technical voice (exact rational results from `FINDINGS.md`, honest model scope boundaries, reproduction command, once-per-thread footer) and verify `verify_apros_gate.py /tmp/carbon_cert_q_pr_body.md --dupes --strict` passes `0/0`.
8. Commit cleanly, push `study/carbon-cert-q`, and open PR via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/carbon-cert-q --title "..." --body-file /tmp/carbon_cert_q_pr_body.md`.
9. Verify live PR body passes `verify_apros_gate.py --dupes --strict` (`0/0`), wait for GitHub Actions CI (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch`) until ALL matrix jobs are green (fix cleanly if anything fails), write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike19_carbon_cert_q/PR_SHIP_RECEIPT.md` (`<= 25` lines) with PR URL, number, head SHA, CI check summary, `SHA256SUMS` count, and live `apros 0/0` confirmation, and clean up `/tmp/definition_pr_carbon_cert_q`.
