# Task: Ship Verified Study PR to `Moissanite-Labs/weft-loom`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/deliverable/`
- Contents: 31 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (32 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `Moissanite-Labs/weft-loom`
- Base branch: `main`
- New branch: `study/validity-relevance-dual-gate`
- Target path inside repo: `studies/validity-relevance-dual-gate/`
- Related prior PR to reference: `#68` (`studies/embedded-deterministic-graph-layer/`)

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b
   gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/repo -- --depth 1
   ```
2. Check out a new branch `study/validity-relevance-dual-gate` from `main`.
3. Copy all 32 files (preserving subdirectory `lean/`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/deliverable/` into `studies/validity-relevance-dual-gate/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/validity-relevance-dual-gate/`.
4. Inside `studies/validity-relevance-dual-gate/`, verify:
   - `sha256sum -c SHA256SUMS` -> **31/31 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V11`..`V14`), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `VALIDITY_RELEVANCE_DUAL_GATE_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/validity-relevance-dual-gate && git commit -m "Add validity-and-relevance dual-gated graph highway study"`) and push branch `study/validity-relevance-dual-gate` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - Reference `#68` naturally as the preceding embedded-graph study whose consistent-decoy failure mode this study closes and characterises.
   - State the verified facts concisely:
     - 16 paired seeds, 15 stored parameters per predictor, matched arithmetic budget per packet, 48 `Init`-only Lean 4 theorems verified by `leanchecker --fresh` and axiom audit, 3-mode Python replay parity, SHA-256 preregistration and frozen-backbone digests.
     - Structural binding (`Valid` and `Bound`) closes all 512 broken and 512 disjoint consistent decoys (`891/1,024`, matching dense) with zero composition loss (`939/1,152`).
     - Calibrated relevance closes 488/512 marked same-name decoys, gaining +170 over dense and +185 over validity-only across composition and same-name decoys (16/16 wins each, Holm `p = 1/2,048`; +204 over binding-only on marked decoys, 435 vs 231), while losing 19 answers on composition alone (adjusted `p = 7/1,024`).
     - Honest limits and negatives: neutral indistinguishable decoys hit an exact Bayes ceiling of `772/1,024` (252 conflicting labels across 512 byte-identical visible pairs; dual gate scores 664); under 90% decoys with half the cues neutral, raising the gate threshold from 0.5 to 0.9 cuts error from 31.57% to 17.21% vs dense 17.91%; soft mixing ties the hard dual gate and joint training leads by +27 pooled (`p = 1`), so freezing shows no reliable advantage at this scale.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/PR_BODY.md --dupes --strict` and fix any failure/warning until `0 failures, 0 warnings`.
8. Open the PR on `Moissanite-Labs/weft-loom` targeting `main`:
   ```bash
   gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/validity-relevance-dual-gate --title "Add validity-and-relevance dual-gated graph highway study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/PR_BODY.md
   ```
9. Live read-back check: fetch the live PR body via `gh pr view <NUM> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b/PR_BODY_LIVE.md` and run `verify_apros_gate.py --dupes --strict` on it (`0 failures, 0 warnings`).
10. Wait for GitHub Actions / CI checks on the PR (`gh pr checks <NUM> --repo Moissanite-Labs/weft-loom --watch`) and record the exact status of every check (including CodeQL).
11. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b` cleanly so no temp clone remains.
12. Write the compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi401b_validity_relevance_dual_gate/NANO_SHIP_LPI401B_RECEIPT.md` containing:
    - PR URL & number
    - Head branch & commit SHA
    - Target folder & file count + `sha256sum -c SHA256SUMS` result (`31/31 OK`)
    - `verify_apros_gate.py` results (staged files + draft body + live read-back)
    - Live CI check table (every check name and conclusion)
    - Confirmation that `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi401b` was removed and source deliverable untouched.
