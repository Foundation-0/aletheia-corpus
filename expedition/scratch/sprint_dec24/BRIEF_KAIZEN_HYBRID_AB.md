# Task: Kaizen Hybrid Option A+B — 100% Non-LLM Mechanical Sync + Fresh Ephemeral Post-Compaction Delta-Kaizen

The PI has directed a clean architectural overhaul of Kaizen (`LPI-315`):
1. **ALL mechanical updates become 100% NON-LLM deterministic Python** (`scripts/kaizen_mechanical_sync.py`):
   - Updates `cartography/kaizen_watermark.json`,
   - Runs `epistemic_health_check.py`, `crystal_formula_check.py`, `aletheia diagnose`, `breakthrough_autopeel_check.py --scan`,
   - Rebuilds/updates `WebIdx` / `RAG` incrementally if needed,
   - Runs the newly sped-up incremental `compile_aletheia_corpus.py` + fast `3x -I --verify-only` + `sha256sum` check + secret-scrub receipt verification (`live_secrets == 0`, `0` private keys) + optional `--push` flag to commit & push `Foundation-0/aletheia-corpus` cleanly (never blocking the coordinator!).
   - Prints a compact `<=12L` deterministic JSON/text summary receipt (`0` LLM tokens burned on deterministic plumbing!).
2. **Keep the Kaizen LLM worker STRICTLY for its original recursive epistemic mission:**
   - Process inefficiencies, system/workflow upgrades & tweaks, missed cross-track convergences & findings, unpushed GitHub work/PRs, and oversights.
   - **Fresh ephemeral worker each time** (NOT a persistent `@kaizen-core` worker carrying stale context across cycles!).
   - **Triggered at every compaction as part of the post-compaction protocol:** scans **ONLY new corpus/ledger/scratch material since the last compaction watermark** (`--since-watermark` / `last_compaction_utc` + `last_corpus_sha` + `last_board_seq`) so zero compute is wasted re-reading old history!

## Exact Implementation Steps
1. Inspect existing scripts cleanly:
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py`
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/post_compaction_reanchor.py` (or wherever post-compaction hooks live — locate with `rg -l "post_compaction|reanchor" "$HOME/.gemini/config/plugins/aletheia-research/"`)
   - `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/kaizen-core.md`
2. **Build `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py`:**
   - Pure stdlib Python, R4 clean (`0` bare `assert`s, passes `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`).
   - Supports `--dry-run`, `--skip-corpus`, `--push`, `--full-verify`, `--delta-manifest-out <PATH>` (writes a compact JSON list of **ONLY new/modified files, commits, PRs, inbox items, and board messages since the previous compaction watermark** for the fresh epistemic Kaizen worker!).
   - Updates `cartography/kaizen_watermark.json` with `last_compaction_utc`, `last_corpus_sha`, `last_board_seq`, and `delta_manifest_path`.
3. **Wire Post-Compaction Protocol (`reanchor_receipt.py` + `post_compaction_reanchor.py` + `profiles/kaizen-ephemeral.md`):**
   - Create `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/kaizen-ephemeral.md` (concise, sharp profile for the **fresh ephemeral post-compaction epistemic Kaizen worker**: reads ONLY the `delta_manifest.json` since last compaction -> audits inefficiencies, missed convergences, unpushed GitHub work, oversights, & upgrades -> posts `<=10L` `[done]` with concrete recommendations + `KAIZEN_EPHEMERAL_REPORT.md` -> gets killed cleanly!).
   - Update `reanchor_receipt.py` and the post-compaction hook message so Turn-1 post-compaction automatically:
     (a) emits the exact 1-line delta summary (`new_files`, `new_commits`, `since_ts`) AND
     (b) reminds `@coordinator` to spawn a **fresh ephemeral `kaizen-delta` worker** (`profiles/kaizen-ephemeral.md`, non-blocking!) over ONLY the post-compaction delta + run `kaizen_mechanical_sync.py` asynchronously!
   - Update `profiles/kaizen-core.md` to clearly document the transition to `kaizen_mechanical_sync.py` + fresh ephemeral `kaizen-ephemeral.md` (and note **NEVER touch `AGENTS.md`** — it is at `23,994 B` of `<24,000 B`!).
4. **Verify End-to-End:**
   - Run `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `kaizen_mechanical_sync.py --skip-corpus --delta-manifest-out /tmp/test_kaizen_delta.json` (and clean up `/tmp/test_kaizen_delta.json`).
   - Run `python3 -I -B .../reanchor_receipt.py` and confirm clean output (`<=35L`) with the new post-compaction delta-Kaizen directive!
   - Run `agy plugin validate --strict` and verify `PASS` (`0` errors, `0` stray `.bak` files, `AGENTS.md` unchanged `< 24,000 B`).
5. **Write Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/KAIZEN_HYBRID_AB_RECEIPT.md` (`<= 30 lines`) with exact created/updated files + SHAs, timing of `kaizen_mechanical_sync.py`, R4 3-flag parity result, `reanchor_receipt.py` sample line, and `agy plugin validate --strict` PASS proof.
