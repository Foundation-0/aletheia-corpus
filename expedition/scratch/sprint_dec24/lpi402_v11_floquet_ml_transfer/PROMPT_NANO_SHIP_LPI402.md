# Task: Ship Verified Study PR to `Moissanite-Labs/weft-loom`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/deliverable/`
- Contents: 27 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (28 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `Moissanite-Labs/weft-loom`
- Base branch: `main`
- New branch: `study/floquet-gyroscopic-ml-transfer`
- Target path inside repo: `studies/floquet-gyroscopic-ml-transfer/`
- Related pure-math Stage-1 PR to reference: `[REDACTED_SECRET:private_org_ref]#51`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402
   gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/repo -- --depth 1
   ```
2. Check out a new branch `study/floquet-gyroscopic-ml-transfer` from `main`.
3. Copy all 28 files (preserving `lean/` subdirectory) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/deliverable/` into `studies/floquet-gyroscopic-ml-transfer/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/floquet-gyroscopic-ml-transfer/`.
4. Inside `studies/floquet-gyroscopic-ml-transfer/`, verify:
   - `sha256sum -c SHA256SUMS` -> **27/27 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20`), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `FLOQUET_ML_TRANSFER_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/floquet-gyroscopic-ml-transfer && git commit -m "Add Floquet and gyroscopic operator transfer study for learning and games"`) and push branch `study/floquet-gyroscopic-ml-transfer` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - Reference `[REDACTED_SECRET:private_org_ref]#51` naturally as the companion pure-mathematics study whose alternating-contraction, rotating-damper, and pulsed-scheduling laws this study tests under preregistered learning and game benchmarks.
   - State the verified results honestly (both what transferred and what failed):
     - 55 `Init`-only Lean 4 theorems verified by `leanchecker --fresh` and independent `#print axioms` audit, 18,836 exact oracle checks, 9 CSV tables reproduced byte-identically across 3 Python modes, SHA-256 preregistered 16-seed primary family (16 Holm-adjusted exact paired sign tests: 10 wins, 5 losses, 1 unresolved, zero exact ties).
     - Alternating recurrence: two individually unstable maps (mean squared errors above `10^180` alone) contract quadratically by `9/16` per two steps, yet the tuned pair (`0.02872`) loses to a tuned static diagonal filter (`0.009345`) and Nesterov (`0.02214`), tuning makes both maps individually stable, Chebyshev beats the original expansive pair (`0.005321` vs `0.01330`), and cyclic learning rates lose to Polyak on 15/16 seeds.
     - Rotating damping: velocity friction grows squared state to `101.19x` by step 247 (damping `0.1`), whereas rotating damping (`0.5`, rate `-1.5`) reduces it to `0.007503` in 20 steps (rate `-0.25` fails as predicted), beating extragradient and optimistic descent in both pooled game tests, while ordinary position decay can stabilise a bilinear game and Hamiltonian descent solves clean single planes in one step and wins the pooled noisy test.
     - Pulsed scheduling: quadratic allocation cost rises by curvature times variance; unequal learning rates beat constant rates on terminal training loss across all 16 seeds; under bursts, concave utility drops `1/2 -> 1/4` while threshold reward rises `0 -> 40`; at equal saturating cost, `80/120` queries at level 3 double output to `2` while also doubling raw input.
     - Honest scope: synthetic linear-operator benchmarks, no trained adversarial-network claim; classical ingredients marked N0, combined proofs and preregistered tests marked N1.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/PR_BODY.md --dupes --strict` and fix any failure/warning until `0 failures, 0 warnings`.
8. Open the PR on `Moissanite-Labs/weft-loom` targeting `main`:
   ```bash
   gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/floquet-gyroscopic-ml-transfer --title "Add Floquet and gyroscopic operator transfer study for learning and games" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/PR_BODY.md
   ```
9. Live read-back check: fetch the live PR body via `gh pr view <NUM> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402/PR_BODY_LIVE.md` and run `verify_apros_gate.py --dupes --strict` on it (`0 failures, 0 warnings`).
10. Wait for GitHub Actions / CI checks on the PR (`gh pr checks <NUM> --repo Moissanite-Labs/weft-loom --watch`) and record the exact status of every check (including CodeQL).
11. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402` cleanly so no temp clone remains.
12. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi402_v11_floquet_ml_transfer/NANO_SHIP_LPI402_RECEIPT.md` containing:
    - PR URL & number
    - Head branch & commit SHA
    - Target folder & file count + `sha256sum -c SHA256SUMS` result (`27/27 OK`)
    - `verify_apros_gate.py` results (staged files + draft body + live read-back)
    - Live CI check table (every check name and conclusion)
    - Confirmation that `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi402` was removed and source deliverable untouched.
