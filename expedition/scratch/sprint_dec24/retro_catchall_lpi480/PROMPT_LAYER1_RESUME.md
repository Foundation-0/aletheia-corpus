# LPI-480 Layer 1 Resume — Finish Remaining Sweep + Seal Collision Matrix & Receipt

Previous run (`layer1_indexer_vibe.log`) ALREADY completed and 3-mode verified:
- `tools/epistemic_web_indexer.py` (`theorem_lean: 340`, `node_count: 2024`, `edge_count: 29834`, `verified: true`)
- `scripts/epistemic_health_check.py` (K-09 RAG freshness guard; `health_final.json` PASS on freshness)
- `cartography/epistemic_rag.sqlite` (`b633e73037f06a0d...`)
- `scratch/sprint_dec24/retro_catchall_lpi480/sweep/run_required_tools.py` and `build_collision_matrix.py`
- Most of the 45 missing LPIs already have `.portal.json` and `.caelis.json` in `scratch/sprint_dec24/retro_catchall_lpi480/sweep/`.

DO NOT redo the indexer edits or rebuild `epistemic_rag.sqlite` unless a check fails.

## Remaining Tasks (Finish Fast & Clean)
1. Inspect `scratch/sprint_dec24/retro_catchall_lpi480/sweep/` and resume `run_required_tools.py` ONLY for the remaining LPIs from `BLIND_SPOT_MANIFEST.json` that do not yet have valid non-empty `.portal.json` and `.caelis.json` files (skip already-completed LPIs).
2. Run `build_collision_matrix.py` to generate:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_COLLISION_MATRIX.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_COLLISION_MATRIX.md` (Rank Top 25 cross-domain collisions between the Dec 26–31 blind-spot LPIs and prior corpus / Bayt al-Hikma / Foundation-0 / Lean theorems / ML kernels; highlight non-obvious exact-operator bridges and rank Top 10 for Layer-3 Phase-1 Resonance Ring).
3. Verify zero missing primary LPIs (`missing_from_rag` count vs `BLIND_SPOT_MANIFEST.json` 80 primary Dec 26–31 LPIs) and include exact counts + SHA-256 digests (`EPISTEMIC_WEB_INDEX.json`, `epistemic_rag.sqlite`, `LAYER1_COLLISION_MATRIX.{json,md}`, 3-mode verification statuses, `health_final.json` freshness check) in:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_RECEIPT.md`
4. Keep summary compact and exit cleanly as soon as all three output files exist and pass sanity checks.
