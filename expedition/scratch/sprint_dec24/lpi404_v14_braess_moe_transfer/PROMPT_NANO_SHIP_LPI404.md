# Task: Ship Verified Study PR to `Moissanite-Labs/weft-loom`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/deliverable/`
- Contents: 36 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (37 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS_WITH_FIXES`, 7/7 checks passed, 1-line wording fix applied at `FINDINGS.md:12`, `apros` re-verified `0/0`, `SHA256SUMS` resealed `36/36 OK`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `Moissanite-Labs/weft-loom`
- Base branch: `main`
- New branch: `study/braess-moe-resilience-transfer`
- Target path inside repo: `studies/braess-moe-resilience-transfer/`
- Related pure-math Stage-1 PR to reference: `[REDACTED_SECRET:private_org_ref]#54`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404
   gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/repo -- --depth 1
   ```
2. Check out a new branch `study/braess-moe-resilience-transfer` from `main`.
3. Copy all 37 files (preserving `lean/` and `lean/GridResilience/` subdirectories) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/deliverable/` into `studies/braess-moe-resilience-transfer/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/braess-moe-resilience-transfer/`.
4. Inside `studies/braess-moe-resilience-transfer/`, verify:
   - `sha256sum -c SHA256SUMS` -> **36/36 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `BRAESS_MOE_TRANSFER_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/braess-moe-resilience-transfer && git commit -m "Add Braess routing, N-1 failover, inhibitory coupling, and optimizer shock transfer study"`) and push branch `study/braess-moe-resilience-transfer` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - Reference `[REDACTED_SECRET:private_org_ref]#54` naturally as the companion pure-mathematics study whose Braess paradox, N-1 line-outage redistribution, negative-stiffness stability, and inertia-droop shock bounds this study tests under preregistered mixture-of-experts routing, failover, inhibitory attention, and online update simulations.
   - State the verified results honestly (both what transferred and what failed):
     - 206 `Init`-only Lean 4 theorems (including 24 new transfer theorems) verified by `leanchecker --fresh` and independent `#print axioms` audit, 10 CSV tables reproduced byte-identically across 3 strict Python modes, SHA-256 preregistered 16-seed primary family (16 Holm-adjusted exact paired sign tests at alpha = 0.05: 14 reject with unanimous signs, raw p = 1/32768, Holm-adjusted p = 1/2048; 12 support the registered direction, 2 reverse it, and 2 tie on every seed).
     - Shortcut routing and slot limits: selfish routing raises 99th-percentile cost from 1.4498 to 1.7958 and both selfish routing and a small load-balance penalty drop 16.43% of central traffic; Pigouvian pricing eliminates central drops yet raises the 99th percentile to 1.5000, and hot softmax also drops 0% (tie). At 600 tokens, adding a shortcut lowers total quadratic loss from 3 to 14/5 while raising the busiest worker from 300 to 360 requests against 330 slots (12/11 utilisation) and shrinking safe flow from 11/5 to 11/6; pricing still drops 8.28% across central thermal batches while a cap-aware plan drops 0%.
     - N-1 failover: full targeted reserve serves 100% against 75.12% for uniform reserve; however, at 40% of the extra slots, admission control serves 89.61% against 65.63% for targeting, and greedy detours black out in 2 rounds instead of 3.
     - Inhibitory couplings: effective resistance classifies all 384/384 signed couplings correctly against 71 and 78 errors for two fixed norm thresholds, yet even the stable phase witness misses the numerical lock cutoff on all 16/16 runs.
     - Online updates and integral feedback: plain descent matches clean inertia/droop limits in 320/320 cells, while Heavy Ball fails 64/114 predicted passes (first significant reversal); under noise, gradient clipping lifts passes from 49 to 114 and Adam to 126, while RMSProp passes 0 at the shared step sizes (second reversal). Both undamped integral updates pass 40/80 cells (tie), with an exact boundary case exceeding 1/2 on explicit step 6.
     - Honest scope and attribution: synthetic batches, small networks, and simulated costs (no hardware benchmark); classical Braess, Wardrop, LODF, Kuramoto, and inertia-droop bounds are marked N0, the preregistered paired transfer suite and `Init`-only Lean proofs are marked N1, and no N2 claim is made.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/PR_BODY.md --dupes --strict` and fix until `0 failures, 0 warnings`.
8. Open the PR on `Moissanite-Labs/weft-loom`:
   ```bash
   gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/braess-moe-resilience-transfer --title "Add Braess routing, N-1 failover, inhibitory coupling, and optimizer shock transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/PR_BODY.md
   ```
9. Perform live read-back verification (`gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/PR_BODY_LIVE.md`) and run `verify_apros_gate.py --dupes --strict` on the live body -> confirm `0 failures, 0 warnings`.
10. Poll `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` (or loop cleanly until all checks complete) and confirm ALL CI checks (including CodeQL) PASS.
11. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi404/` completely and verify source deliverable checksums remain `36/36 OK`.
12. Write a compact receipt (`<= 40 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi404_v14_braess_moe_transfer/NANO_SHIP_LPI404_RECEIPT.md` containing: PR URL, PR number, commit SHA, branch name, file count, `SHA256SUMS` status, `apros` draft & live-body status, live CI table, and cleanup confirmation.
