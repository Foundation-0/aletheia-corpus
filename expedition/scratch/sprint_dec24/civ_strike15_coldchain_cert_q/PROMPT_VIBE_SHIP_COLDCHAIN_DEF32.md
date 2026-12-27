# Ship ColdChainCert-Q to [REDACTED_SECRET:private_org_ref]#32

Source deliverable: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike15_coldchain_cert_q/deliverable/`
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!

## Exact Steps (Fast & Clean — DO NOT re-run slow full mutation_tests.py; all 738/738 mutations & 3-mode parity are already verified and sealed in `ASTRA_R2_AUDIT_RECEIPT.md` and `SHA256SUMS`!)
1. **Quick Integrity Confirmation:**
   - Inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike15_coldchain_cert_q/deliverable/`:
     - Run `sha256sum -c SHA256SUMS` (confirm 9/9 files OK).
     - Run `python3 -I -B -W error verify_coldchain_certs.py` once (fast check: confirm exit 0 and SHA-256 `3ab54e9baee0c6b0c79f02f9a8db5209f869c726292e2c97d0a7fe735fefb8fa`).
     - Confirm zero `__pycache__`, zero `/home/` paths, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md` and `README.md`.
2. **Clone/Stage in `[REDACTED_SECRET:private_org_ref]`:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/definition-coldchain-cert-q-pr` (matching exact `studies/<name>/` convention used by PRs `#28`, `#29`, `#30`, `#31`!).
   - Create branch `feat/coldchain-cert-q`, copy all 9 sealed files + `SHA256SUMS` from `deliverable/` into `studies/coldchain-cert-q/` (preserving `certs/`), verify `sha256sum -c SHA256SUMS` exits `0` inside `studies/coldchain-cert-q/`.
   - Commit cleanly (NO AI trailers, NO `/home/` paths), push `feat/coldchain-cert-q` to `[REDACTED_SECRET:private_org_ref]`, and open PR via `gh pr create`!
3. **Strict `apros` Gate Pre-Post AND Live Read-Back:**
   - Draft `/tmp/coldchain_pr_body.md`: Raz's direct, technically dense voice, highlighting the exact WHO `2°C–8°C` off-grid solar-PCM vaccine cold-chain breakthrough (`1797/16 = 112.3125 h` certified zero-sun/zero-battery holdover across the full 27-cell uncertainty box vs `189/4 = 47.25 h` standard ice-bank ceiling -> `+347/252 = +137.70%` certified worst-case autonomy gain inside the same 24 kg footprint, reaching `3594/4259 = 84.39%` of the First-Law energy limit; `144,393` continuous-time steps, `433,179` differential inequalities, `1,306,233` coefficient bounds, `738/738` mutations killed pinned & unpinned, `3/3` Python modes, `9/9 SHA256SUMS`).
   - ZERO em-dashes (U+2014), ZERO `/home/` paths, ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), include `> Automated posting by agentic team with human oversight.` once at the bottom.
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/coldchain_pr_body.md --dupes --strict` passes `0/0` BEFORE `gh pr create`!
   - Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/coldchain_pr_live.md` and confirm `verify_apros_gate.py /tmp/coldchain_pr_live.md --dupes --strict` passes `0/0` LIVE!
   - Check `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` (wait up to 30s if pending) to capture CI status.
4. Write a concise `<= 15` line receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike15_coldchain_cert_q/PR_SHIP_RECEIPT.md`.
