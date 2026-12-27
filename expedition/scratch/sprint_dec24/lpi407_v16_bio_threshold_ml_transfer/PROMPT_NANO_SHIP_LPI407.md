# Ship Verified Study PR to `Moissanite-Labs/weft-loom` (`studies/bio-threshold-ml-transfer/`)

You are shipping a blinded-audited, verified research study to `Moissanite-Labs/weft-loom` via a clean pull request.

- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/deliverable`
- **Target repo:** `Moissanite-Labs/weft-loom`
- **Target subdirectory:** `studies/bio-threshold-ml-transfer`
- **Branch name:** `studies/bio-threshold-ml-transfer`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/NANO_SHIP_LPI407_RECEIPT.md`

## Strict Rules
- Work in an isolated SSD clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407` (NEVER `/tmp`). Clean it up (`chmod -R u+w ... && rm -rf ...`) after writing the receipt.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Never use `pkill`, `killall`, or `leanchecker --help`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR title and body!
- **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**, **ZERO `.lake/` or `__pycache__/` directories**.

## Exact Shipping Steps
1. **Clone & Branch:**
   - Clone `Moissanite-Labs/weft-loom` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/repo`, confirm `origin/main` is clean, and create branch `studies/bio-threshold-ml-transfer`.
2. **Stage Verified Deliverable:**
   - Copy ONLY the shipped deliverable files (all 41 files listed in `SHA256SUMS` plus `SHA256SUMS` itself; strictly exclude `.lake/` and `__pycache__/`) into `studies/bio-threshold-ml-transfer/`.
   - Run `(cd studies/bio-threshold-ml-transfer && sha256sum -c SHA256SUMS)` and confirm `41/41 OK` (`RC=0`).
   - Verify `git status` shows ONLY `studies/bio-threshold-ml-transfer/` files (42 files; no `.lake`, no `__pycache__`, no `.html`).
   - Confirm `0` `/home/` paths, `0` em-dashes, `0` internal IDs, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md`, `BIO_THRESHOLD_ML_TRANSFER_REPORT.md`, and `README.md`.
3. **Commit & Push:**
   - Commit with a clean factual message (e.g., `Add epidemic-threshold, self-training ceiling, and expert-pool transfer study`).
   - Push branch: `git push -u origin studies/bio-threshold-ml-transfer`. Record exact commit SHA.
4. **Draft & Gate PR Body (`apros`), Open PR & Live Read-Back:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/PR_BODY.md` in crisp, dense, honest prose matching `FINDINGS.md`:
     - Reference `[REDACTED_SECRET:private_org_ref]#56` as the upstream threshold-law proof base.
     - Summarize exact verified results & honest boundaries: 361 `Init`-only Lean 4.37.1 theorems (`31` new transfer + `330` source), all 12 primary contrasts passed Holm correction across 20 preregistered tests on 16 paired seeds (`7/8` stress forecasts held; totals `214` wins, `17` ties, `89` reversals); hub damping `91/100` vs uniform `> 900/109` on one block while two linked blocks require uniform decay and saturation rose in 15/16 runs (`10/19` gap closure); temporary clamp release rebounded `16/16`, pre-peak step 18 beat peak 19 `16/16` while noisy coupling reversed `7/9`; self-training ceiling `44` steps at 95% / 10x dropped to `37` under 5% verifier false positives, finite batches lost exact traces `15/16` at 229/230, and 1-error repair raised 94%/40-step median exact count `0 -> 242/2,048`; cooperative experts gained globally above `1/12` inter-group variance while `3/4` mixing or `40%` contributor overhead reversed the gain, and pruning matched `6,144` exhaustive subsets; N0 source laws / N1 transfer proofs & checks; synthetic-only scope.
     - End with the exact once-per-thread footer on its own line:
       `> Automated posting by agentic team with human oversight.`
   - Run pre-post gate:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/PR_BODY.md --dupes --strict
     ```
     Must be `0` failures and `0` warnings!
   - Open PR via:
     ```bash
     gh pr create --repo Moissanite-Labs/weft-loom --base main --head studies/bio-threshold-ml-transfer --title "Add epidemic-threshold, self-training ceiling, and expert-pool transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/PR_BODY.md
     ```
   - Live read-back check:
     ```bash
     gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/LIVE_PR_BODY.md
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407/LIVE_PR_BODY.md --dupes --strict
     ```
5. **Wait for CI Checks & Write Receipt:**
   - Run `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` until all checks complete green (incl. CodeQL). Record exact check pass count.
   - Verify committed `SHA256SUMS` matches source byte-for-byte.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi407`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi407_v16_bio_threshold_ml_transfer/NANO_SHIP_LPI407_RECEIPT.md` (`<= 35` lines) with status, PR URL/number, branch, commit SHA, SHA256SUMS match, `apros` pre-post & live read-back, CI check summary, and cleanup confirmation.
