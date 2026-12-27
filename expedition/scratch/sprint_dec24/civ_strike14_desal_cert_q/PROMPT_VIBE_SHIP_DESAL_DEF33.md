# Ship DesalCert-Q to [REDACTED_SECRET:private_org_ref]#33

Source deliverable: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike14_desal_cert_q/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!

## Exact Steps (Fast & Clean — DO NOT re-run slow full mutation_tests.py; all 292/292 mutations & 3-mode parity are already verified and sealed in `ASTRA_R2_AUDIT_RECEIPT.md` and `SHA256SUMS`!)
1. **Quick Integrity Confirmation:**
   - Inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike14_desal_cert_q/deliverable/`:
     - Run `sha256sum -c SHA256SUMS` (confirm 10/10 files OK).
     - Run `python3 -I -B -W error verify_desal_certs.py` once (fast confirmation, exit 0).
     - Confirm zero `__pycache__`, zero `/home/` paths, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md` and `README.md`.
2. **Clone/Stage in `[REDACTED_SECRET:private_org_ref]`:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/definition-desal-cert-q-pr` (matching exact `studies/<name>/` convention used by PRs `#28`–`#32`!).
   - Create branch `feat/desal-cert-q`, copy all 10 sealed files + `SHA256SUMS` from `deliverable/` into `studies/desal-cert-q/` (preserving `certs/`), verify `sha256sum -c SHA256SUMS` exits `0` inside `studies/desal-cert-q/`.
   - Commit cleanly (NO AI trailers, NO `/home/` paths), push `feat/desal-cert-q` to `[REDACTED_SECRET:private_org_ref]`, and open PR via `gh pr create`!
3. **Strict `apros` Gate Pre-Post AND Live Read-Back:**
   - Draft `/tmp/desal_pr_body.md`: Raz's direct, technically dense voice, highlighting the exact SWRO desalination breakthrough (`45%` recovery staged 8-element vessel + 2 bar inter-stage boost cuts specific energy consumption by at least `350837/8388608` (`4.18%`) across all `649` uncertainty cells, `265273/4194304` (`6.32%`) at center, and `131371/2097152` (`6.26%`) in worst case while cutting lead-element flux by at least `24052925/8388608` L/(m² h); within `< 1/30` of the exact `377/200` kWh/m³ physical energy floor across `2,619` floor cells; disturbance cliff relative width `7/5344`; `292/292` distinct mutations killed pinned & unpinned = `584/584`, `3/3` Python modes, `0` floats, `10/10 SHA256SUMS`).
   - ZERO em-dashes (U+2014), ZERO `/home/` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), include `> Automated posting by agentic team with human oversight.` once at the bottom.
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/desal_pr_body.md --dupes --strict` passes `0/0` BEFORE `gh pr create`!
   - Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/desal_pr_live.md` and confirm `verify_apros_gate.py /tmp/desal_pr_live.md --dupes --strict` passes `0/0` LIVE!
   - Check `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` (wait up to 30s if pending) to capture CI status.
4. Write a concise `<= 15` line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike14_desal_cert_q/PR_SHIP_RECEIPT.md`.
