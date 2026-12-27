# Ship Verified Study PR to `Moissanite-Labs/weft-loom` (`studies/vertical-collapse-ml-transfer/`)

You are shipping a blinded-audited, verified research study to `Moissanite-Labs/weft-loom` via a clean pull request.

- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/deliverable`
- **Target repo:** `Moissanite-Labs/weft-loom`
- **Target subdirectory:** `studies/vertical-collapse-ml-transfer`
- **Branch name:** `studies/vertical-collapse-ml-transfer`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/NANO_SHIP_LPI406_RECEIPT.md`

## Strict Rules
- Work in an isolated SSD clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406` (NEVER `/tmp`). Clean it up (`chmod -R u+w ... && rm -rf ...`) after writing the receipt.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Never use `pkill`, `killall`, or `leanchecker --help`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR title and body!
- **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**, **ZERO `.lake/` or `__pycache__/` directories**.

## Exact Shipping Steps
1. **Clone & Branch:**
   - Clone `https://github.com/Moissanite-Labs/weft-loom.git` (or `gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/repo`), verify `origin/main` is clean, and create branch `studies/vertical-collapse-ml-transfer`.
2. **Stage Verified Deliverable:**
   - Copy ONLY the shipped deliverable files (all 41 files listed in `SHA256SUMS` plus `SHA256SUMS` itself; strictly exclude `.lake/` and `__pycache__/`) into `studies/vertical-collapse-ml-transfer/`.
   - Run `(cd studies/vertical-collapse-ml-transfer && sha256sum -c SHA256SUMS)` and confirm `41/41 OK` (`RC=0`).
   - Verify `git status` shows ONLY `studies/vertical-collapse-ml-transfer/` files (no `.lake`, no `__pycache__`, no `.html`).
   - Run quick hygiene grep confirming `0` `/home/` paths, `0` em-dashes, `0` internal IDs.
   - Verify `verify_apros_gate.py --dupes --strict` exits 0 (`0` failures, `0` warnings) on `FINDINGS.md`, `VERTICAL_COLLAPSE_ML_TRANSFER_REPORT.md`, and `README.md`.
3. **Commit & Push:**
   - Commit with a clean factual message (e.g., `Add vertical-collapse, rigidity-rank, and compression-cliff transfer study`).
   - Push branch: `git push -u origin studies/vertical-collapse-ml-transfer`. Record exact commit SHA.
4. **Draft & Gate PR Body (`apros`), Open PR & Live Read-Back:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/PR_BODY.md` in crisp, dense, honest prose matching `FINDINGS.md`:
     - Reference `[REDACTED_SECRET:private_org_ref]#55` as the upstream structural-rigidity and controlled-collapse proof base.
     - Summarize the exact verified results & honest boundaries (319 `Init`-only Lean 4.37.1 theorems incl. 39 transfer theorems; 18 preregistered Holm-corrected contrasts across 16 paired seeds; mirror pruning and ridge tie on zero lateral drift while ridge wins task loss 16/16 `p_Holm=9/16384`; mirror smoothing reduces quantisation drift vs independent rounding 16/16 while unequal scales break exact protection and slanted channels double variance `2 -> 4`; rigidity rank auditing catches 16/16 exact conic defects; full prestress sign reversal destabilises 16/16 vs 6/16 single-edge flips; Euler buckling continuous at loads 3 and 3/2 vs discontinuous cusp jump `> 3r` dropping accuracy `221/256 -> 71/256`, and strong decay removing the cliff at dense-accuracy cost `1 -> 169/256`; N0 structural laws / N1 transfer proofs and checks; synthetic-block scope).
     - End with the exact once-per-thread footer on its own line:
       `> Automated posting by agentic team with human oversight.`
   - Run pre-post gate:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/PR_BODY.md --dupes --strict
     ```
     Must be `0` failures and `0` warnings! Fix if needed before creating PR.
   - Open PR via:
     ```bash
     gh pr create --repo Moissanite-Labs/weft-loom --base main --head studies/vertical-collapse-ml-transfer --title "Add vertical-collapse, rigidity-rank, and compression-cliff transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/PR_BODY.md
     ```
   - Perform live read-back verification of the posted PR body:
     ```bash
     gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/LIVE_PR_BODY.md
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406/LIVE_PR_BODY.md --dupes --strict
     ```
5. **Wait for CI Checks & Write Receipt:**
   - Run `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` (or poll with `gh pr checks` cleanly until all checks complete — incl. CodeQL). Record exact check pass count (e.g., `8/8 pass`).
   - Verify commit tree `SHA256SUMS` matches source `deliverable/SHA256SUMS` byte-for-byte.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi406`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi406_v15_vertical_collapse_ml_transfer/NANO_SHIP_LPI406_RECEIPT.md` (`<= 35` lines) with:
     - Status (`PASS` / `FAIL`)
     - PR URL & number, branch name, exact commit SHA
     - `SHA256SUMS` match (`41/41 OK` + manifest SHA-256 parity vs source)
     - `apros` pre-post & live read-back results (`0/0`)
     - CI check list & pass count
     - Cleanup confirmation.
