# Ledger Merge, P451-P454 Integration, SOP-12 Queue Stub & Native 70-Card Braid Refresh

You are an Aletheia cartographer/thin-worker (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`). Keep context `<250K`, use `rg -n` and `<=120L` slices, never dump large files.

## Tasks (Strictly Scoped — Do NOT touch `scratch/*HITCHHIKE*` or `wc-*` or `sili-vertical`)
1. **Merge `P451–P454` Operator Cards (`66 -> 70`):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_PRX_PARITY.json` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PORTAL_DEC05_PRX_PARITY_REPORT.md` (bounded slices).
   - Verify schema parity with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/operator_cards.json` (idempotent merge: no duplicate card IDs, valid JSON, deterministic formatting).
   - Merge cleanly so `cartography/operator_cards.json` contains all 70 cards (`66 + 4`).
2. **Update Ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`):**
   - Append the verified `P451–P454` rows (from `PORTAL_DEC05_PRX_PARITY_REPORT.md`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (check tail first to avoid duplicates!).
   - Per **SOP-12**, append a timestamped queue stub + preregistration note in `EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md` logging the 5 new PI portals dispatched right now to `portal-hitchhike` (`astroautomata.github.io/trait-hitchhiking-web`, `2611.14683v2`, `2612.06321v1`, `paperbreakdown.com/abs/2612.06321`, `2310.02207v3`) with SHA-256 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_portal_dec05_hitchhike.md`.
   - Confirm `aletheia diagnose` (`PYTHONPATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose ...`) introduces 0 new alerts on `frontier_portals.md` + `AUDIT_LOG.md`.
3. **Refresh 70-Card Native `braid_hypergraph` Frontier:**
   - Run the native C11 `braid_hypergraph` binary (or `forward_unlock_explorer.py` parity check) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sili_standby_accel/` across the 70-card `cartography/operator_cards.json`.
   - Record the top-10 constructive pairs/triples (and firewall/destructive-interference counts) cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (updating the Wave-2 frontier section without clobbering history) and write a compact receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LEDGER_PRX_MERGE_RECEIPT.md`.
4. **Read-Only Host RAM Diagnostic (K-06):**
   - Run `ps -eo pid,ppid,rss,comm,args --sort=-rss | head -n 15 | cut -c1-140` + `free -h` so we know why `MemAvailable` was `7.2 GiB` (do NOT kill anything — report only!).
5. **Finish cleanly (SOP-17):**
   - Compute SHA-256 of `operator_cards.json` and `LEDGER_PRX_MERGE_RECEIPT.md`.
   - Post a `<=8L / <=1,500 B` `[done]` message via `post_message` with exact card count, top-3 braids, SHA-256s, and top RAM consumers, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
