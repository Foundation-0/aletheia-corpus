# Atomic 17-Card Portal Merge (`70 -> 87` Cards, `P455..P471`) + Whole-87 Native `braid_hypergraph`

You are an Aletheia cartographer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`). Keep context `<250K`, use bounded slices, never dump full ledgers.

## Input Bundles (ALL 4 Verified & Ready — Do NOT Modify `wc-*` or `sili-vertical`)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_HITCHHIKE.json` (3 cards: `P455..P457`) + `PORTAL_DEC05_HITCHHIKE_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_BANKVAL_ABC.json` (4 cards: remap provisional IDs cleanly to `P458..P461`) + `PORTAL_DEC05_BANKVAL_ABC_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_JEPA_SPHERE.json` (5 cards: remap provisional IDs cleanly to `P462..P466`) + `PORTAL_DEC05_JEPA_SPHERE_REPORT.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CARDS_PORTAL_DEC05_EKA_QPH_BIO.json` (5 cards: remap provisional IDs cleanly to `P467..P471`) + `PORTAL_DEC05_EKA_QPH_BIO_REPORT.md`

## Tasks
1. **Clean Atomic Merge into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/operator_cards.json` (`70 -> 87`):**
   - Check existing 70 cards in `cartography/operator_cards.json` (`P454` is highest existing portal ID).
   - Assign clean, unique sequential IDs (`P455..P471`, preserving cross-references inside any card's fields if it referenced a provisional `TMP_*` ID!) and merge idempotently (`87` total cards, `0` duplicates, schema-valid `OPERATOR_CARD_V1`).
   - Run `forward_unlock_explorer.py` selftest (`3x -I -B`) + schema validation!
2. **Update Ledgers (`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`):**
   - Append concise verified entries for `P455..P471` (with exact novelty/scope/license/obstruction tags and report SHA-256s) to `cartography/frontier_portals.md`.
   - Append the top `SOP-12` preregistered Stage-1 hypotheses from all 4 reports (including `EKA-1-26B` `~105 LOC` `A3-MLA + LatentMoE` `.slqw v5` 8 GB fit, `P455+Fragile-Edits` Price-nullspace HALO guard, `Datology 95/5+20%` curriculum, `Tufa QAT+L15` sampler, `bank_of_values + TokenPage` 4x global KV cut) to `cartography/EXPERIMENTATION_QUEUE.md` and log the timestamped SHA-256 batch preregistration entry in `verification/AUDIT_LOG.md`.
   - Confirm `aletheia diagnose` introduces `0` new alerts!
3. **Run Whole-87 Native C11 `braid_hypergraph` (`100%` C11=Py Parity!):**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sili_standby_accel/` native C11 `braid_hypergraph` across ALL 87 cards in `cartography/operator_cards.json` and verify `100%` parity against Python `forward_unlock_explorer.py`!
   - Highlight NEW cross-wave super-braids (pairs & triples linking `P455..P471` WITH each other and with `P443..P454` / `HALO` / `SiliQuant` / `SiliGoedel` / `Aletheia`), PLUS firewall walls & destructive-interference rejections!
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UNLOCK_FRONTIER.md` (§31, 87-card Wave-3 frontier) and save receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LEDGER_MERGE_87_RECEIPT.md`.
4. **Verify & Report (`SOP-17`):**
   - Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LEDGER_MERGE_87_RECEIPT.md --safety-scan`.
   - Compute SHA-256 of `operator_cards.json` and `LEDGER_MERGE_87_RECEIPT.md`.
   - Post a concise `<=8L / <=1,500 B` `[done]` message via `post_message` with exact counts, top-3 cross-wave pairs & triples, `diagnose` status, and SHA-256s, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
