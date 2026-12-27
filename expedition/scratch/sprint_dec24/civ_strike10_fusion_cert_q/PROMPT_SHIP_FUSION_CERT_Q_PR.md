You are shipping the sealed **FusionCert-Q** study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike10_fusion_cert_q/deliverable/` as a clean Pull Request to `[REDACTED_SECRET:private_org_ref]` under `studies/fusion-cert-q/`.

MANDATORY FIRST STEP:
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing the PR body or checking Markdown files.

Steps:
1. Inspect `deliverable/` (`FINDINGS.md`, `README.md`, `METHODS.md`, `SHA256SUMS`) and confirm `sha256sum -c SHA256SUMS` passes `12/12` in `deliverable/` right now.
2. Fresh-clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` into `/tmp/ship_def_fusion_cert_q`, create branch `feat/fusion-cert-q-tokamak-vde`.
3. Copy `deliverable/.` into `studies/fusion-cert-q/` (zero `__pycache__`, zero `.pyc`).
4. Inside `/tmp/ship_def_fusion_cert_q/studies/fusion-cert-q/`:
   - Run `sha256sum -c SHA256SUMS` -> MUST be `12/12 OK`.
   - Run the independent checker across all 3 CPython modes (`python3 -I -B check_fusion_certificate.py`, `python3 -I -O -B check_fusion_certificate.py`, `python3 -I -B -W error check_fusion_certificate.py`) -> MUST exit `0` with identical SHA-256 digest!
   - Run `python3 -I -B mutation_tests.py` -> confirm `169/169` pinned & `169/169` unpinned mutants rejected (`0` false accepts, `0` crashes)!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on `README.md`, `FINDINGS.md`, and `METHODS.md` (`0` failures, `0` warnings).
   - Confirm zero `/home/` paths, zero em-dashes, zero internal IDs (`R4`, `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `Wave-*`, `Round-*`).
5. Commit cleanly (`git add studies/fusion-cert-q`, single commit, NO AI trailers or internal IDs), push branch `feat/fusion-cert-q-tokamak-vde` to `origin`.
6. Draft `/tmp/fusion_pr_body.md` following `apros` (exact numbers from `FINDINGS.md`, honest reduced lumped-coil/vessel VDE model scope vs 2D free-boundary MHD / halo currents, exact reproduction commands, and `> Automated posting by agentic team with human oversight.` once at bottom). Verify `verify_apros_gate.py /tmp/fusion_pr_body.md --dupes --strict` is `0/0`!
7. Open PR against `[REDACTED_SECRET:private_org_ref]` (`main`), wait up to 90s for CI `verify` check to turn GREEN (`gh pr checks`), fetch live PR body via `gh pr view <url> --json body --jq .body > /tmp/fusion_live.md` and verify `verify_apros_gate.py /tmp/fusion_live.md --dupes --strict` is `0/0`!
8. Clean up `/tmp/ship_def_fusion_cert_q` and `/tmp/fusion_*.md`, and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike10_fusion_cert_q/PR_SHIP_RECEIPT.md` (`<= 25 lines`) with live PR URL, commit SHA, `12/12 SHA256SUMS`, 3-mode digest, mutation counts, CI check status, and live `apros 0/0` receipt!
