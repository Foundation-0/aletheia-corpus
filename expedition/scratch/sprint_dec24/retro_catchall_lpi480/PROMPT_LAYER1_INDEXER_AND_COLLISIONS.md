# Retroactive Layer 1 — Fix & Backfill `epistemic_web_indexer.py` + `epistemic_health_check.py` + Deterministic All-Pairs Collision Matrix (`LPI-480`)

## Context
During a forensic audit (`LPI-479`/`LPI-480`), we discovered TWO silent bugs that froze cross-portal discovery for 75 hours (`Dec 28 18:29 CST -> Dec 31 21:30 CST`):
1. `tools/epistemic_web_indexer.py` uses a naive literal substring check `FORBIDDEN_PATH_TOKENS = ('/home/', '/Users/', 'private-publish/', 'private-publish\\')`, so harmless prose like `"0 /home/ leaks"` or a quoted 3rd-party bug report crashed the entire indexer silently (`PRIVACY_VIOLATION`) inside `kaizen_mechanical_sync.py`.
2. Even after unblocking those 3 lines, `tools/epistemic_web_indexer.py` STILL only indexes legacy heading formats (`portal: 651`, `theorem_lean: 3`), missing **`45/80` (`69/116` incl. sub-refs) Dec 26–31 `LPI-350..480` threads**, all **470** `scratch/sprint_dec24/` substantive research directories, and all **Dec 24–31 standalone `.lean` theorem modules**!
3. `scripts/epistemic_health_check.py` kept reporting `HEALTHY health=100.0 alerts=0` even while `cartography/epistemic_rag.sqlite` and `EPISTEMIC_WEB_INDEX.json` were 75 hours stale!

## Exact Deliverables
Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition` (plugin scripts at `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/`).
Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/`.

1. **Fix `tools/epistemic_web_indexer.py` (Clean, Pure-Stdlib, Zero Bare `assert`s, R4 3-Mode Safe):**
   - Replace the naive literal substring check on `/home/` and `/Users/` in `validate_privacy_guard` with a precise fail-closed regex that STILL strictly blocks real leaked user paths (`/(?:home|Users)/[A-Za-z0-9._-]+/[A-Za-z0-9._/-]+`, e.g. `[REDACTED_SECRET:unix_home_path]/...`) AND blocks `private-publish/`, while NOT false-triggering on harmless audit phrases like ``0 `/home/` leaks`` or `<author-home>/`!
   - Extend the parser (preserving 100% backwards compatibility with existing nodes and schema `aletheia.hyperspheric_epistemic_web_index.v1`) to also ingest:
     - All `LPI-350..480+` threads from `cartography/PI_IDEAS_LEDGER.md` (node type `portal` or `track` — check existing allowed node types in `epistemic_web_indexer.py` and `epistemic_rag_graph.py` first so `--verify` stays 100% green!),
     - All recent `frontier_portals.md` sections that didn't use legacy `### P<num>` headers (e.g. `## ` / `### ` / `- **` Dec 26–31 portal entries),
     - All substantive standalone `.lean` theorem files under `scratch/sprint_dec24/` (extracting module name, theorem count, and operator tags into `theorem_lean` nodes — lifting `theorem_lean` from `3` to `50+`!).
     - Ensure every ingested node text is sanitized of any real `/home/<user>/` path before storing (or strip host prefix to `~/...`) so the indexer NEVER crashes on local path strings inside scratch markdowns!
2. **Add Fail-Loud RAG Freshness Check to `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py`:**
   - Check mtime of `cartography/epistemic_rag.sqlite` and `cartography/EPISTEMIC_WEB_INDEX.json` against newest mtime of `cartography/frontier_portals.md` and `cartography/PI_IDEAS_LEDGER.md`. If RAG is stale by `> 6 hours` behind the ledgers (or `> 24h` old), emit an explicit `K-09` warning/alert (never silent `100.0 HEALTHY`!).
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` runs cleanly and `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` passes!
3. **Rebuild Live Index & RAG Graph + Verify R4 3-Mode:**
   - Run `python3 -I -B tools/epistemic_web_indexer.py --build --hyperspheric-fold --no-gh` (verify `verified: true`!).
   - Run `python3 -I -B tools/epistemic_rag_graph.py --build --verify` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error` for `--verify`).
   - Confirm `missing_from_rag` for `LPI-350..480` drops from `45/80` to **`0/80`** and `theorem_lean` jumps from `3` to `>= 25`!
4. **Run Deterministic All-Pairs Cross-Portal Collision Sweep Over Previously Unindexed Blind-Spot LPIs:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/BLIND_SPOT_MANIFEST.json`.
   - For EVERY ONE of the `45` previously-unindexed `LPI-350..480` threads, run `tools/portal_ingest_interpose.py` AND `tools/caelis_interpose.py` (using the newly rebuilt `epistemic_rag.sqlite`!) to surface the top **cross-pillar** (different domain/pillar!) exact-operator collisions and 3-body Cayley hyperspheric triangles that were completely invisible during the 75-hour freeze!
   - Write:
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_COLLISION_MATRIX.json`
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_COLLISION_MATRIX.md` (ranked Top 25 cross-domain collisions with exact bare operators, source LPI, target historical/prior track, and specific raw T0 re-entry pointer!).
     - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_catchall_lpi480/LAYER1_RECEIPT.md` (`<=25` lines summarizing before/after RAG node counts, freshness check, and top 5 recovered collisions).
