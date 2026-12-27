# Ship Verified Study PR to `Moissanite-Labs/weft-loom` (`studies/transport-dissipation-ml-transfer/`)

You are shipping a blinded-audited, verified research study to `Moissanite-Labs/weft-loom` via a clean pull request.

- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/deliverable`
- **Target repo:** `Moissanite-Labs/weft-loom`
- **Target subdirectory:** `studies/transport-dissipation-ml-transfer`
- **Branch name:** `studies/transport-dissipation-ml-transfer`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/NANO_SHIP_LPI408_RECEIPT.md`

## Strict Rules
- Work in an isolated SSD clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408` (NEVER `/tmp`). Clean it up (`chmod -R u+w ... && rm -rf ...`) after writing the receipt.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Never use `pkill`, `killall`, or `leanchecker --help`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR title and body!
- **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**, **ZERO `.lake/` or `__pycache__/` directories**.

## Exact Shipping Steps
1. **Clone & Branch:**
   - Clone `Moissanite-Labs/weft-loom` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/repo`, confirm `origin/main` is clean, and create branch `studies/transport-dissipation-ml-transfer`.
2. **Stage Verified Deliverable:**
   - Copy ONLY the shipped deliverable files (all 54 files listed in `SHA256SUMS` plus `SHA256SUMS` itself; strictly exclude `.lake/` and `__pycache__/`) into `studies/transport-dissipation-ml-transfer/`.
   - Run `(cd studies/transport-dissipation-ml-transfer && sha256sum -c SHA256SUMS)` and confirm `54/54 OK` (`RC=0`).
   - Verify `git status` shows ONLY `studies/transport-dissipation-ml-transfer/` files (55 files; no `.lake`, no `__pycache__`, no `.html`).
   - Confirm `0` `/home/` paths, `0` em-dashes, `0` internal IDs, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md`, `TRANSPORT_DISSIPATION_ML_TRANSFER_REPORT.md`, and `README.md`.
3. **Commit & Push:**
   - Commit with a clean factual message (e.g., `Add transport-routing, non-reversible sampling, and precision-dissipation transfer study`).
   - Push branch: `git push -u origin studies/transport-dissipation-ml-transfer`. Record exact commit SHA.
4. **Draft & Gate PR Body (`apros`), Open PR & Live Read-Back:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/PR_BODY.md` in crisp, dense, honest prose matching `FINDINGS.md`:
     - Reference `[REDACTED_SECRET:private_org_ref]#57` as the upstream exact optimal-transport, detailed-balance, gradient-flow, and precision-dissipation proof base.
     - Summarize exact verified results & honest boundaries: 392 `Init`-only Lean 4.37.1 theorems (`20` new transfer + `372` reused, `lake build --wfail` + `leanchecker --fresh` clean, 0 `sorryAx`/custom axioms); 20 preregistered Holm-corrected contrasts across 16 paired seeds (`16/20` passed Holm; `170` wins, `73` ties, `77` reversals; `320` pairs verified by independent exact oracle across 3 modes); headline finding on sampling: adding a steady current lowered long-run variance on `48/48` cyclic problems while keeping target, edge traffic, and lag-1 correlation fixed, yet slowed mixing time on `23` and improved it on `1` (`1/2/13` seed sign test, Holm `p = 45/4096`), and on trees the constraints lock the transition matrix; 2-swap routing matched optimal on `15/16` ordinary 4-token batches while 3-cycle rotations saved `1..7` on 16 constructed batches where every 2-swap raised cost; single critic certified distance exactly and missed squared cost by twice the gap product; at step `2/L`, explicit descent alternated on the steep axis and converged orthogonally, extragradient damped rotation yet lost `16/16` on the pure quadratic, and the concave implicit root raised energy `-2 -> -1/2`; current/traffic weighting attained exact continuous TUR floor `2` while a discrete update gave `18/25` (`<= 9/5` with entropy), and hiding 1 terminal camouflaged a driven `-1/3` vs `-2/3` layer as `-7/9` both ways; honest N0/N1 tags and finite-problem scope.
     - End with the exact once-per-thread footer on its own line:
       `> Automated posting by agentic team with human oversight.`
   - Run pre-post gate:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/PR_BODY.md --dupes --strict
     ```
     Must be `0` failures and `0` warnings!
   - Open PR via:
     ```bash
     gh pr create --repo Moissanite-Labs/weft-loom --base main --head studies/transport-dissipation-ml-transfer --title "Add transport-routing, non-reversible sampling, and precision-dissipation transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/PR_BODY.md
     ```
   - Live read-back check:
     ```bash
     gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/LIVE_PR_BODY.md
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408/LIVE_PR_BODY.md --dupes --strict
     ```
5. **Wait for CI Checks & Write Receipt:**
   - Run `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` until all checks complete green (incl. CodeQL). Record exact check pass count.
   - Verify committed `SHA256SUMS` matches source byte-for-byte.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi408`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi408_v17_transport_dissipation_ml_transfer/NANO_SHIP_LPI408_RECEIPT.md` (`<= 35` lines) with status, PR URL/number, branch, commit SHA, SHA256SUMS match, `apros` pre-post & live read-back, CI check summary, and cleanup confirmation.
