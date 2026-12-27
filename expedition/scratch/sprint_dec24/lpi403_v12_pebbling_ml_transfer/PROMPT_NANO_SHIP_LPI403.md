# Task: Ship Verified Study PR to `Moissanite-Labs/weft-loom`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/deliverable/`
- Contents: 28 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (29 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `Moissanite-Labs/weft-loom`
- Base branch: `main`
- New branch: `study/reversible-pebbling-ml-transfer`
- Target path inside repo: `studies/reversible-pebbling-ml-transfer/`
- Related pure-math Stage-1 PR to reference: `[REDACTED_SECRET:private_org_ref]#52`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403
   gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/repo -- --depth 1
   ```
2. Check out a new branch `study/reversible-pebbling-ml-transfer` from `main`.
3. Copy all 29 files (preserving `lean/` subdirectory) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/deliverable/` into `studies/reversible-pebbling-ml-transfer/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/reversible-pebbling-ml-transfer/`.
4. Inside `studies/reversible-pebbling-ml-transfer/`, verify:
   - `sha256sum -c SHA256SUMS` -> **28/28 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `PEBBLING_ML_TRANSFER_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/reversible-pebbling-ml-transfer && git commit -m "Add reversible pebbling and memory-limit checkpointing transfer study"`) and push branch `study/reversible-pebbling-ml-transfer` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - Reference `[REDACTED_SECRET:private_org_ref]#52` naturally as the companion pure-mathematics study whose reversible-pebbling and dissipation-wall bounds this study tests under preregistered checkpointing, key-value cache, and refresh-interval benchmarks.
   - State the verified results honestly (both what transferred and what failed):
     - 162 `Init`-only Lean 4 theorems (124 path-core + 38 transfer) verified by `leanchecker --fresh` and independent `#print axioms` audit, 9 CSV tables reproduced byte-identically across 3 Python modes, SHA-256 preregistered 16-seed primary family (23 Holm-adjusted exact paired sign tests: 7 wins, 9 losses, 2 exact ties, 5 unresolved; 16/23 reject at alpha = 0.05).
     - Backpropagation: at depth 8 with 4 slots, divide takes 25 moves (50 return-trip evaluations) against 27 moves (54 evaluations) for Bennett and uniform chunks, beating Bennett in 11/11 feasible reversible cells and uniform chunks in 7/7 (3,344/3,344 exact gradients matched); however, classical one-way `revolve` uses 18 evaluations whenever irreversibility is allowed, and the clean path-erasure count misses the first acceptable inverse reset count in 318/480 comparisons.
     - Key-value cache: all exact policies recover 100% of full-cache answers and divide beats LRU and sink eviction on old keys, yet periodic replay moves 287,552 bytes/batch against 746,432 for divide (61.5% less traffic under the same 6,144-byte cap), divide wins only 4/16 hard retrieval pairs against 4-bit storage, and on soft attention divide wins 16/16 with ample time and loses 16/16 under tight time.
     - Refresh intervals: the analytical linear-drift optimum (interval 5) hits 16/16 on the ideal control, yet minimises measured cost on 0/16 activation chains, 0/16 key-value chains, and 2/16 inverse chains.
     - Honest scope and attribution: synthetic chain and attention benchmarks with modelled timing and dissipation (no device measurement); Bennett pebbling, Griewank-Walther `revolve`, RevNet, and the arithmetic-geometric mean bound are marked N0; the paired suite and `Init`-only Lean proofs are marked N1; no N2 claim.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/PR_BODY.md --dupes --strict` and fix any failure/warning until `0 failures, 0 warnings`.
8. Open the PR on `Moissanite-Labs/weft-loom` targeting `main`:
   ```bash
   gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/reversible-pebbling-ml-transfer --title "Add reversible pebbling and memory-limit checkpointing transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/PR_BODY.md
   ```
9. Live read-back check: fetch the live PR body via `gh pr view <NUM> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403/PR_BODY_LIVE.md` and run `verify_apros_gate.py --dupes --strict` on it (`0 failures, 0 warnings`).
10. Wait for GitHub Actions / CI checks on the PR (`gh pr checks <NUM> --repo Moissanite-Labs/weft-loom --watch`) and record the exact status of every check (including CodeQL).
11. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403` cleanly so no temp clone remains.
12. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi403_v12_pebbling_ml_transfer/NANO_SHIP_LPI403_RECEIPT.md` containing:
    - PR URL & number
    - Head branch & commit SHA
    - Target folder & file count + `sha256sum -c SHA256SUMS` result (`28/28 OK`)
    - `verify_apros_gate.py` results (staged files + draft body + live read-back)
    - Live CI check table (every check name and conclusion)
    - Confirmation that `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi403` was removed and source deliverable untouched.
