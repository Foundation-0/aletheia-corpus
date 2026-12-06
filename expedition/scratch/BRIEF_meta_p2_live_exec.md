# Brief: `meta-p2-live-exec` — Live Execution of Blinded-PASS Meta Wave-2 Phase-2 (`§6.1 -> §6.2 -> §6.3`)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first. Work strictly in `$HOME/Projects/expedition/scratch/meta_wave2_synth/`.

## Standing PI Authorization & Blinded-PASS Clearance
- **PI Greenlight:** Explicitly approved ("both next waves greenlit!") to utilize expiring Meta credits (`~$62.852681` remaining, **expiring `2026-12-09 15:00 PST`**).
- **Blinded R2 Audit Verdict:** `CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 6)` — `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R2_DEC05.md` (`sha256:ec258942c69397ee5e43874e6921ef7397110aa1da9e32a6508d85ef8c713594`).
- **Closure Receipt:** `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R2_CLOSURE_RECEIPT.md` (`sha256:df0e76939374daa1256628afac207b0713288c3c9af94804100ca363e380052d`).

## Absolute Guardrails (ZERO EXCEPTIONS)
1. **Hard Spend Cap:** Canary `<= $1.00` (est. `$0.795665`); Total Phase-2 `<= $58.00` hard cap (worst-case staged `$55.902401 <= $56 <= $58 <= $62.852681`). NEVER exceed `$58.00`!
2. **Secret Hygiene:** NEVER read, cat, print, or echo `$HOME/Documents/aletheia/setup/chabi/meta.txt` or any API token! Let `run_meta_wave2.py` load the key internally via its verified path.
3. **Frozen Code Integrity:** Verify `run_meta_wave2.py` SHA-256 == `db62bd43bbd8f8380a0db03d860a6d4d1001678ac62374aebb08e9cdb282468c` BEFORE running ANY command! Do NOT edit `run_meta_wave2.py` (if any runtime bug surfaces, PAUSE spend immediately and post `@coordinator [BLOCKER]`).
4. **Phase-1 Immutability:** NEVER mutate Phase-1 `staged/` (`14/14`, `b8292476...`) or Phase-1 `state.json` (`df27436d...`).
5. **STRICT `HOLD_PRIVATE_TOS`:** Keep ALL raw Meta Model API outputs strictly local/private (`chmod 600` on state/tombstones). NEVER upload raw Meta outputs to Hugging Face (`private=False` OR `private=True` — keep strictly local!).
6. **Host Guard (`K-06`):** During `§6.3` offline Lean `4.36.0` + `leanchecker --fresh` verification, cap parallelism conservatively (`<= 2–4` workers depending on live `MemAvailable` so host RAM never drops below `3 GiB`!). `PYTHONDONTWRITEBYTECODE=1`, `PYCACHE=0`.

## Exact Execution Sequence (Read `AUDIT_META_WAVE2_P2_R2_DEC05.md` §6 Verbatim First!)

### Step 0 — Pre-Flight Verification (`$0.00`)
- Read §6 of `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R2_DEC05.md` to get exact verified §6.1, §6.2, and §6.3 CLI invocations.
- Confirm `sha256sum` of `run_meta_wave2.py` (`db62bd43...`), `staged_phase2/SHA256SUMS` (`17/17 OK`), and Phase-1 `staged/SHA256SUMS` (`14/14 OK`).

### Step 1 — `§6.1` Mandatory 3-Family Canary (`<= $1.00`)
- Run exact `§6.1` canary command.
- Verify:
  - Total canary cost `<= $1.00`;
  - All 3 families pass `ERR_CANARY_QUALITY_GATE` (valid Lean syntax/proof yield, no HTTP 403/5xx collapse, valid canary state recorded).
- **FAIL-CLOSED:** If canary fails ANY gate, STOP immediately (do NOT proceed to `§6.2`), save diagnostic receipt, and post `@coordinator [BLOCKER]`!

### Step 2 — `§6.2` Live Phase-2 Execution (`16` Shards / `8,800` Rows, `<= $58.00` Hard Cap)
- ONLY after `§6.1` Canary PASS: execute exact `§6.2` live Phase-2 command (`low @ 6144`, `16` Lean `4.36.0` shards).
- Use `run_command` with appropriate `NotificationTimeoutSeconds` (never tight-poll!) to wait cleanly for batch/HTTP completion.
- If any fatal runtime bug or unexpected billing drift (`>$58.00`) appears, STOP/cancel immediately and post `@coordinator [BLOCKER]`.
- Record exact batch IDs, completion counts, tombstones (`0600`), exact spend, and estimated remaining Meta balance.

### Step 3 — `§6.3` Offline `$0.00` `leanchecker --fresh` Victory Harvest
- Run exact `§6.3` offline Lean `4.36.0` + `leanchecker --fresh` verification across all Phase-2 outputs (conservative worker count to respect host RAM!).
- Compute exact counts: total rows returned, total syntactically valid proofs, total `leanchecker --fresh` `RC=0` zero-sorry `ALLOWED_LEAN_AXIOMS`-clean theorems, unique non-trivial theorems, per-family breakdown, and combined Phase-1 + Phase-2 total!
- Verify `SHA256SUMS` of harvested private artifacts and confirm `0` Phase-1 mutation and `0` HF uploads.

## Deliverables
1. Write comprehensive receipt `$HOME/Projects/expedition/scratch/META_WAVE2_P2_LIVE_EXEC_RECEIPT.md` (with canary spend/pass, Phase-2 spend/remaining balance, batch IDs, `leanchecker --fresh` verified theorem counts, per-family table, and SHA-256s).
2. Append concise verified summary + SHA-256 to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
3. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` (or `[BLOCKER]` if halted) with exact spend, verified theorem counts, remaining Meta balance, receipt path + SHA-256, and call `swarm_wait`.
