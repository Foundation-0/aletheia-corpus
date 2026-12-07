# Worker Brief: `corpus-p90` — Rule-8 Secret-Scrubbed Archival Sync to `Foundation-0/aletheia-corpus#1` (Pass 90)

## Mission & Strict Resource Constraints
- **CPU-ONLY ARCHIVAL SYNC.** NEVER touch GPU, PyTorch, HF models, `epistemic_rag.sqlite`, `track-s194-siliqwen-v2/`, or `track-s199-loopedqwen-symbiosis/` (`council-s194-r2` and `council-s199-r2` are active on those directories!).
- **NO CLAUDE.** Zero `unix_home_path` leaks. Keep context `< 300K`.

## Procedure (`SOP-8` Standard — `Foundation-0/aletheia-corpus` is `isPrivate=true` / `INTERNAL`!)
1. Verify `gh pr view 1 -R Foundation-0/aletheia-corpus --json state,headRefOid,baseRefName 2>/dev/null` (should be `OPEN`, atop `fcd9335a92fff1d63b38800c4ac9cf1a9b69a460`).
2. Run the secret-scrubbed corpus compiler (`tools/compile_aletheia_corpus.py --include-torus --stage-label sync-s20-s193r2-s195-s198-p241-pass90`) folding Pass 90 cleanly (`VALUE_CAPTURE_LEDGER.json v1.2.84`, `UNIFIED_OPERATOR_ATLAS.md §6.93`, `UNLOCK_FRONTIER.md`, `UNLOCK_TREE.json`, `EXPERIMENTATION_QUEUE.md`, `SHARED_WORKSPACE.md`, `EPISTEMIC_WEB_INDEX.*`, `AUDIT_LOG.md`, `KAIZEN_CHANGELOG.md`, `track-s193-gemma4-e4b/`, `track-s195-biosonar-geometry/`, `track-s196-natural-wave-atlas/`, `track-s197-morpho-cosmic-atlas/`, `track-s198-chemosensory-math/`, `scratch/PORTALS_P241_LOOPEDQWEN.md`, `scratch/p241_loopedqwen_link_dag.json`, and all new audit reports `AUDIT-S191..S199`!). Exclude active WIP `track-s194-siliqwen-v2/` & `track-s199-loopedqwen-symbiosis/` if still being audited.
3. Run ALL verification gates BEFORE pushing:
   - **3-mode `-I` `--verify-only` & `--self-test` parity:** `-I -B`, `-I -O -B`, `-I -B -W error`!
   - **`sha256sum -c SHA256SUMS`** (`100%` OK!).
   - **`SECRET_SCRUB_RECEIPT.json`** (`0` live secrets, `WEIGHTS=0`, `ELF=0`, `SQLITE_DB=0`, `PYCACHE=0`, `OVER_95MIB=0`!).
   - **Collaborator-branch conflict check:** `git fetch origin` + `git merge-tree` against `origin/main` and `origin/outside/pulse-check-prereg` (`2/2 RC=0`, zero conflicts!).
   - `git commit -s` and push strict-FF to `Foundation-0/aletheia-corpus#1` (NEVER `--force`, NEVER `--admin`).
4. Confirm live `gh pr view 1 -R Foundation-0/aletheia-corpus --json headRefOid,state 2>/dev/null` matches pushed SHA.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (pushed commit SHA, tracked file count, `SHA256SUMS` count, `SECRET_SCRUB_RECEIPT` `0` secrets, `3x -I --verify-only` PASS, `merge-tree RC=0`) AND call `swarm_wait` in the **same final turn**!
