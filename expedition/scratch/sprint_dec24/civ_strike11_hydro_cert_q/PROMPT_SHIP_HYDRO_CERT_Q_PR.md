You are shipping the sealed **HydroCert-Q** study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike11_hydro_cert_q/deliverable/` as a clean Pull Request to `[REDACTED_SECRET:private_org_ref]` under `studies/hydro-cert-q/`.

MANDATORY FIRST STEP:
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing the PR body or checking Markdown files.

Steps:
1. Inspect `deliverable/` (`FINDINGS.md`, `README.md`, `METHODS.md`, `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` passes `16/16` in `deliverable/` right now.
2. Fresh-clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` into `/tmp/ship_def_hydro_cert_q`, create branch `feat/hydro-cert-q-water-hammer`.
3. Copy `deliverable/.` into `studies/hydro-cert-q/` (zero `__pycache__`, zero `.pyc`).
4. Inside `/tmp/ship_def_hydro_cert_q/studies/hydro-cert-q/`:
   - Run `sha256sum -c SHA256SUMS` -> MUST be `16/16 OK`.
   - Run the independent checker across all 3 CPython modes (`python3 -I -B verify_hydro_certs.py`, `python3 -I -O -B verify_hydro_certs.py`, `python3 -I -B -W error verify_hydro_certs.py`) -> MUST exit `0` with identical SHA-256 digest!
   - Run `python3 -I -B mutation_tests.py` -> confirm `261/261` pinned & `261/261` unpinned mutants rejected (`10/10` controls pass)!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on `README.md` and `FINDINGS.md` (`0` failures, `0` warnings).
   - Confirm zero `/home/` paths, zero em-dashes, zero internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`).
5. Commit cleanly (`git add studies/hydro-cert-q`, single commit, NO AI trailers or internal IDs), push branch `feat/hydro-cert-q-water-hammer` to `origin`.
6. Draft `/tmp/hydro_pr_body.md` following `apros` (exact numbers from `FINDINGS.md`, honest 1D MOC scope & limitations, exact reproduction commands, and `> Automated posting by agentic team with human oversight.` once at bottom). Verify `verify_apros_gate.py /tmp/hydro_pr_body.md --dupes --strict` is `0/0`!
7. Open PR against `[REDACTED_SECRET:private_org_ref]` (`main`), wait up to 90s for CI `verify` check to turn GREEN (`gh pr checks`), fetch live PR body via `gh pr view <url> --json body --jq .body > /tmp/hydro_live.md` and verify `verify_apros_gate.py /tmp/hydro_live.md --dupes --strict` is `0/0`!
8. Clean up `/tmp/ship_def_hydro_cert_q` and `/tmp/hydro_*.md`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike11_hydro_cert_q/PR_SHIP_RECEIPT.md` (`<= 25 lines`) with live PR URL, commit SHA, `16/16 SHA256SUMS`, 3-mode digest, mutation counts, CI check status, and live `apros 0/0` receipt!
