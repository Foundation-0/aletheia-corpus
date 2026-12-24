# Mission: AlphaXiv 12h Portal Pulse Scout (Iteration 13)

## Rules & Constraints
- Host constraints: `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `THIRD_PARTY_PRS=0`, `SPEND_USD=0`, `WEIGHTS=0`.
- Keep context clean; read MCP schemas in `$HOME/.gemini/antigravity-cli/mcp/alphaxiv/` only for the tools you call.
- **K-11 Anti-Skim Depth (MANDATORY):** Never log a hit from title/abstract alone. For every candidate promoted (top 2–4 genuinely new candidates max), call `alphaxiv:get_paper_content` and read the actual theorems, exact operators, equations, and proofs/ablations (plus `get_paper_code` if public code exists).

## Step-by-Step Procedure
1. **Load Deduplication State:**
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json` to see iteration 12 state, seen arXiv IDs, and schema.
   - Check recent entries of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (bounded slice / `rg`) so zero duplicates are added.
2. **Pull Fresh Feeds via `alphaxiv` MCP:**
   - Call `get_hot_feed` and `get_for_you_feed`.
   - Call `discover_papers` with 2–3 targeted queries covering:
     (a) Exact math / algebraic number theory / Pell / modular / combinatorics / formal Lean proofs,
     (b) Theoretical / mathematical physics (Kerr superradiance, spectral/Darboux/inertia/caustics, lattice/Hagedorn/Ising),
     (c) Weight-space geometry / low-bit quantization / spectral Hessian conditioning / looped or recurrent latent reasoning, plus an orthogonal `SOP-28` non-ML/non-number-theory probe (e.g., optics, grid stability, dynamical systems, bio-geometry).
3. **Deduplicate & Shortlist:**
   - Filter out all IDs already present in `alphaxiv_portal_state.json` or `frontier_portals.md`.
   - Pick the top `2–4` genuinely new high-signal papers (if `0` new papers clear the exact-operator resonance bar, record `NEW_PROMOTED=0` in `alphaxiv_portal_state.json` and receipt, and exit cleanly!).
4. **Full-Paper Read (`K-11`) & Turn-0 Bare-Operator Interposition (`SOP-19`):**
   - For each shortlisted paper, fetch full content via `alphaxiv:get_paper_content` (and `get_paper_code` if applicable).
   - Strip domain labels (Stage A -> Stage B bare mathematical/physical operators) and run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<title>" --text "<bare operator summary>" --json`
     across all 7 pillars (`epistemic_rag.sqlite`, do NOT pass `--rag-db`).
   - Apply Law 5 strictly: keep ONLY genuine exact-operator transfers, obstructions, or falsifiable quantitative bridges (zero vocabulary analogies!).
5. **Update Disk State & Receipts:**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/alphaxiv_portal_state.json` (bump to iteration `13`, UTC timestamp, add newly seen/evaluated IDs, preserve existing schema/history!).
   - For genuine verified hits ONLY:
     - Append concise structured portal entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
     - If any hit warrants an immediate falsifiable Stage-1 experiment AND current open WIP stays `<=25` (currently `14/25`), add at most `1–2` sharp entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
     - Write detailed findings to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_pulse_iter13_report.md`.
   - Write a concise receipt (`<=20L`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/alphaxiv_pulse_iter13_receipt.txt` containing:
     `ITERATION=13`, `SCANNED_COUNT`, `NEW_DEDUP_COUNT`, `FULL_READ_COUNT`, `PROMOTED_COUNT`, `PROMOTED_IDS`, `STATE_JSON_SHA`, `REPORT_PATH`, `HYGIENE=PASS`, `PYCACHE=0`.
6. **Final Turn Protocol:**
   - In your final turn, call `post_message` (`<=8L`, `<=1,500 B`, starting with `@coordinator [done] AlphaXiv Pulse Iter 13: ...`, citing receipt path, SHA-256, scanned/full-read/promoted counts, and 1-line summary per promoted hit or quiet skip) AND `swarm_wait(since=7874)` in the same turn (never end with `tool_calls=[]`).
