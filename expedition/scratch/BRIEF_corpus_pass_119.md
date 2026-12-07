# Brief: Blinded-Certified Card Merge (`HBRI` + `R1..R13` Reality Spelunking) + `aletheia-corpus` Sync Pass #119 (`SOP-8`)

## Objective
Merge ALL newly **Blinded-Council-Certified (`PASS`, `P0: 0 | P1: 0`)** operator cards into `cartography/operator_cards.json`, re-run `braid_hypergraph` / `UNLOCK_FRONTIER.md` / `frontier_portals.md`, and sync `Foundation-0/aletheia-corpus` (`corpus/bulk-initial-import`, NEVER touch `main` or `PR #2`!) per **SOP-8** (`$0`, `WEIGHTS=0`, `0` secrets, `0` conflicts).

## Certified Sources to Merge (ALL Blinded `PASS 0 P0 | 0 P1`!)
1. **`HBRI` Stage-1 (`AUDIT_HBRI_STAGE1_R3_DEC05.md` `PASS 0|0|11`):** `CARDS:fd05a6c3` (from `scratch/HBRI_R3_CLOSURE_RECEIPT.md @ 0b4d6335`).
2. **Wave-A Reality Spelunking (`RP-1..RP-7`, `AUDIT_REALITY_WAVEA_R3_DEC05.md` UNANIMOUS `PASS 0|0|0`):** `CARDS:1529475c` (from `scratch/REALITY_WAVEA_R3_CLOSURE_RECEIPT.md @ 2b24a415`).
3. **Wave-B Reality Spelunking (`R8..R13`, `AUDIT_REALITY_WAVEB_R3_DEC05.md` `PASS 0|0|9`):** `CARDS:4269e9f6` (from `scratch/REALITY_WAVEB_R3_CLOSURE_RECEIPT.md @ 046c6b02`).

## Exact Steps
1. Verify current `cartography/operator_cards.json` (`89` cards, `9700b8ee`) and exact SHAs of the 3 certified card files above (`fd05a6c3`, `1529475c`, `4269e9f6`).
2. Merge all 3 certified card sets cleanly into `cartography/operator_cards.json` (assigning sequential unique IDs, verifying ZERO duplicate IDs, ZERO fabricated status tags, ZERO smuggled `cancels_locks`, `100%` schema-valid JSON).
3. Re-run `braid_hypergraph` / `braid_matcher` (`3x -I -B` deterministic) across the expanded card graph (`89 -> 103+` cards!), recording exact verified pair/triple/firewall counts and updating `cartography/UNLOCK_FRONTIER.md`, `cartography/REALITY_SPELUNKING_ATLAS.md` (marking `R1..R13` `STAGE1_BLINDED_PASS` with exact audit report SHAs!), and `cartography/frontier_portals.md`.
4. Run the secret-scrubbed **`aletheia-corpus`** compiler (`Foundation-0/aletheia-corpus`, branch `corpus/bulk-initial-import`, matching Pass #118 in `scratch/CORPUS_PASS_118_RECEIPT.md`):
   - Confirm `3x -I --verify-only` bit-exact, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` == `0` secrets, `0` conflicts, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`.
   - Push cleanly to `origin corpus/bulk-initial-import` (verify `PR #1` stays `MERGEABLE`; **NEVER touch `main` or `PR #2`!**).
5. Run single-path `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <PATH> --safety-scan` on `operator_cards.json`, `REALITY_SPELUNKING_ATLAS.md`, and your receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/CORPUS_PASS_119_RECEIPT.md`.
6. In your FINAL turn, post `<=8L` / `<=1,500 B` `[done]` message (card count `89 -> N`, exact `braid_hypergraph` pair/triple/firewall counts, pushed `aletheia-corpus` SHA + `PR #1 MERGEABLE` + `0` secrets, receipt path + SHA-256) AND `swarm_wait(since=<head>)` in the same turn.
