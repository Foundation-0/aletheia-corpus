# Ship ElectroCert-Q to [REDACTED_SECRET:private_org_ref]#31 (with CI Verify Workflow Integration)

Source deliverable: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike13_electro_cert_q/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR body!

## Exact Steps (Fast & Clean — DO NOT modify verified deliverable files unless CI workflow requires a path wrapper!)
1. **Final `-I -B -W error` confirmation:**
   - Inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike13_electro_cert_q/deliverable/`:
     - Run `sha256sum -c SHA256SUMS` (confirm 11/11 OK).
     - Run `python3 -I -B -W error verify_electro_certs.py` (confirm `TOTAL checks=52373 pins=on` and digest `1340b89e5d76da85c48a57428b7180315eb87edf95da82128a37817e4a9881f9`).
     - Run `python3 -I -B -W error mutation_tests.py` (confirm `690/690` mutants killed pinned & unpinned + `31/31` controls, exit 0; note: do NOT run `run_all.py` if it regenerates files or takes minutes—just run `verify_electro_certs.py` and `mutation_tests.py` under `-I -B -W error`!).
2. **Clone/Stage in `[REDACTED_SECRET:private_org_ref]`:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/definition-electro-cert-q-pr` (check existing PRs `#28`, `#29`, `#30` layout & `.github/workflows/` CI verify job so `electro-cert-q/` integrates cleanly into the exact repo conventions and CI runs cleanly!).
   - Create branch `feat/electro-cert-q`, copy all 11 sealed files from `deliverable/` into `electro-cert-q/` (preserving `certs/`), add a clean CI step if needed (matching how `#28`/`#29`/`#30` wire into `.github/workflows/`), verify `sha256sum -c SHA256SUMS` inside `electro-cert-q/` and zero `__pycache__` / zero `/home/` paths!
   - Commit cleanly (NO AI trailers, NO `/home/` paths), push `feat/electro-cert-q` to `[REDACTED_SECRET:private_org_ref]`, and open PR via `gh pr create`!
3. **Strict `apros` Gate Pre-Post AND Live Read-Back:**
   - Draft the PR body to `/tmp/electro_pr_body.md`: Raz's direct voice, exact verified numbers from `FINDINGS.md`, zero em-dashes (U+2014), zero `/home/` paths, zero internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), include `> Automated posting by agentic team with human oversight.` once at the bottom.
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/electro_pr_body.md --dupes --strict` passes `0/0` BEFORE `gh pr create`!
   - After `gh pr create`, read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/electro_pr_live.md` and confirm `verify_apros_gate.py /tmp/electro_pr_live.md --dupes --strict` passes `0/0` LIVE!
   - Wait briefly (up to 60s) or check `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` to capture CI status.
4. Write a concise `<= 15` line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike13_electro_cert_q/PR_SHIP_RECEIPT.md` with PR URL, commit SHA, `11/11 SHA256SUMS`, `52,373` checks / `690/690` mutants, CI status, and live `apros 0/0`.
