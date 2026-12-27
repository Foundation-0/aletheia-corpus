# Task: Ship Verified Study PR to `Moissanite-Labs/weft-loom`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/deliverable/`
- Contents: 43 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (44 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 defects): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `Moissanite-Labs/weft-loom`
- Base branch: `main`
- New branch: `study/hybrid-graph-layer-transfer`
- Target path inside repo: `studies/hybrid-graph-layer-transfer/`
- Related pure-math Stage-1 PR to reference: `[REDACTED_SECRET:private_org_ref]#53`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405
   gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/repo -- --depth 1
   ```
2. Check out a new branch `study/hybrid-graph-layer-transfer` from `main`.
3. Copy all 44 files (preserving `lean/` and all subdirectories under `lean/`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/deliverable/` into `studies/hybrid-graph-layer-transfer/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/hybrid-graph-layer-transfer/`.
4. Inside `studies/hybrid-graph-layer-transfer/`, verify:
   - `sha256sum -c SHA256SUMS` -> **43/43 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `HYBRID_GRAPH_TRANSFER_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/hybrid-graph-layer-transfer && git commit -m "Add hybrid parallel algebraic memory, holonomy audit, and interface width transfer study"`) and push branch `study/hybrid-graph-layer-transfer` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - Reference `[REDACTED_SECRET:private_org_ref]#53` naturally as the companion pure-mathematics study whose Dobrushin contraction, split-stream product, non-abelian holonomy, cycle-packing, and zero-error interface bounds this study tests on hybrid sequence-model and graph-layer tasks.
   - State the verified results honestly (both what transferred and what failed):
     - 280 `Init`-only Lean 4.37.1 theorems across 13 modules verified by `leanchecker --fresh` and independent `#print axioms` audit (28 axiom-free; the remainder use only `propext`, `Classical.choice`, `Quot.sound`), 9 CSV tables reproduced byte-identically across 3 strict Python modes, SHA-256 preregistered 16-seed primary family (9 of 11 registered comparisons pass Holm correction at alpha = 0.05; the remaining 2 tie on every seed).
     - Clean state tracking at depth 128: the parallel deterministic fiber gets 3072/3072 right, while pure mixing and series coupling tie at 1051/3072 each. However, one wrong command leaves the rigid fiber wrong on all 6144/6144 subsequent checked prefixes, and under independent extraction errors at rate 1/20 (depth 32), trusting the first reading falls to 1208/3072 while majority voting reaches 2529/3072 and Bayesian filtering reaches 2543/3072.
     - Relational graph consistency and frustration bounds: on clean graphs, the trained scorer, greedy cycle test, and exact holonomy audit tie at 1728/1728 (with the audit emitting a proof witness for every answer). Fractional cycle weights reach the true violation minimum on 1591/1728 graphs against 1551/1728 for greedy disjoint cycles. On noisy graphs, the hard audit answers 860/3072 queries (733/860 right, expected accuracy 4379/9216 with uniform fallback), whereas belief propagation reaches 2492/3072.
     - Interface communication cliff: for both deterministic and private-randomness zero-error protocols, 0/432 narrower configurations and 144/144 full-width configurations pass. Allowing small error on 24-bit equality bypasses the wall as expected: fresh shared-randomness fingerprints yield 525/65536 false matches at 7 bits and 63/65536 at 10 bits on unequal inputs.
     - Honest scope and attribution: small synthetic sequence, graph, and communication benchmarks with matched observations (group rules supplied to exact heads); classical mixing, holonomy, packing, and communication theorems are marked N0, the combined preregistered transfer suite and `Init`-only Lean proofs are marked N1, and no N2 claim is made.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/PR_BODY.md --dupes --strict` and fix until `0 failures, 0 warnings`.
8. Open the PR on `Moissanite-Labs/weft-loom`:
   ```bash
   gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/hybrid-graph-layer-transfer --title "Add hybrid parallel algebraic memory, holonomy audit, and interface width transfer study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/PR_BODY.md
   ```
9. Perform live read-back verification (`gh pr view <PR_NUM> --repo Moissanite-Labs/weft-loom --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/PR_BODY_LIVE.md`) and run `verify_apros_gate.py --dupes --strict` on the live body -> confirm `0 failures, 0 warnings`.
10. Poll `gh pr checks <PR_NUM> --repo Moissanite-Labs/weft-loom --watch` (or loop cleanly until all checks complete) and confirm ALL CI checks (including CodeQL) PASS.
11. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi405/` completely and verify source deliverable checksums remain `43/43 OK`.
12. Write a compact receipt (`<= 40 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi405_v13_hybrid_graph_ml_transfer/NANO_SHIP_LPI405_RECEIPT.md` containing: PR URL, PR number, commit SHA, branch name, file count, `SHA256SUMS` status, `apros` draft & live-body status, live CI table, and cleanup confirmation.
