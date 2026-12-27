# Ship Sealed `Grid-Cert-Q` Renewable Grid Stability Verifier PR to Canonical Org Repo

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`.

## MANDATORY SKILL READ FIRST
Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` in full before editing prose or drafting the PR body!

## Source Deliverable (Cross-Family Audited & Sealed!)
Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q/deliverable/`
Verified results:
- Droop GFM CCT in `(111/1000, 14/125]` s vs saturation-aware redesigned GFM CCT in `(93/500, 187/1000]` s (`1 ms` tight rational brackets!).
- Guaranteed **> 66.07% CCT gain** (`925/14%`, safe-endpoint ratio `62/37`) at identical current ceiling `I_max = 6/5`, despite identical local eigenvalues `-2 +/- i sqrt(40 sqrt(21) - 4)` (proving linearization blindness!).
- Both 4-bus and 9-bus 100%-renewable low-inertia grids certified across all clearing times in `[0, 3/50]` s (`60 ms`, post-fault eigenvalue real parts `< -4 s^-1`).
- `6/6` certificates accepted across `645` validated steps, `32/32` adversarial mutations rejected (`0` false accepts, `0` crashes), `3x R4` byte-identical (`4445e05dca...`), `16/16 SHA256SUMS` OK, `10.588 s` total CPU runtime.

## Steps to Ship Clean PR
1. Check canonical org repositories via `gh repo list aska-physical --limit 30 --json name,description,defaultBranchRef,isPrivate` and `gh repo list Foundation-0 --limit 30 --json name,description,defaultBranchRef,isPrivate`.
   - Pick the BEST matching public canonical repo (prefer an `aska-physical` power/control/physical-engineering repo if one matches cleanly; otherwise use `[REDACTED_SECRET:private_org_ref]` under `studies/grid-cert-q/`, matching `studies/blood-continuum-ai/` from PR #23!). Do NOT create a new repo (folder-first PR!).
2. Clone that canonical repo freshly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q/org_pr_clone` (do NOT touch any existing workspace checkout!), create feature branch `feat/grid-cert-q-renewable-stability`, and copy `deliverable/` into the matching folder (e.g., `studies/grid-cert-q/`).
3. Scrub ONLY the clone copy (leave `deliverable/` untouched!) so there are:
   - ZERO `__pycache__`/`.pyc`, ZERO `/home/` paths, ZERO secrets, ZERO em dashes (U+2014), ZERO internal IDs (`SOP-*`, `EXP-*`, `LPI-*`, `Track S*`, `CS-*`, `KG-*`, `Wave-*`, `Round 1/2`, `R1/R2/R4` internal jargon — reword "R4 modes" to "interpreter modes" and "AUDIT_R1_ENGINE.md" / internal labels cleanly if needed while keeping all scripts/imports consistent!).
4. Run full verification INSIDE the cloned repo folder:
   - Re-seal `SHA256SUMS` if any doc/prose file was cleaned, and verify `sha256sum -c SHA256SUMS` passes 100%!
   - Re-run `check_grid_certificate.py` across `-I -B`, `-I -O -B`, `-I -B -W error` (confirm byte-identical stdout!)
   - Re-run `mutation_tests.py` (confirm `32/32` killed, `0` crashes!)
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <doc> --dupes --strict` on `README.md`, `THEOREMS.md`, and `FINDINGS.md` — fix any prose violations (`0/0` PASS) and re-seal `SHA256SUMS`!
5. Commit cleanly (`git status` clean, 0 secrets, 0 `/home/` paths), push branch `feat/grid-cert-q-renewable-stability`, and draft `PR_BODY.md` (clean technical prose, ZERO em dashes, ZERO internal IDs, exact verified table & SHA-256 receipts, ending with `> Automated posting by agentic team with human oversight.`).
6. Verify `PR_BODY.md` via `verify_apros_gate.py PR_BODY.md --dupes --strict` (`0/0` PASS!), open the PR via `gh pr create`, fetch the live PR body back via `gh pr view <num> --json body --jq .body`, and confirm live `verify_apros_gate.py --dupes --strict` is `0/0` PASS!
7. Write a compact `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike1_grid_cert_q/PR_SHIP_RECEIPT.md` (`<=20` lines) with live PR URL, target repo & path, commit SHA, `SHA256SUMS` count, `3x R4` SHA-256, `32/32` mutation score, and live `apros 0/0` verdict.
