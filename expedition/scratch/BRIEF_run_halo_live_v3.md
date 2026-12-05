# LIVE MODAL H200 LAUNCH v3: HALO Flagship #1 (`Gemma-4-31B-it` `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

You are an Aletheia live cloud launch & verification engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**READY TO LAUNCH (`#6640` + `#6652`):**
- `wc-opti @ 50f49176deec8efc77fb065feba4e0acf458bc90` (`0 P0 | 0 P1` R8 + `/opti_vol` mount isolation fix + `24/24` `3x -I` PASS)
- Modal profile **`ahraz-arifuddin`** (`$212` balance, secret `whitecircle-halo-api`, vols `loom-hf-cache` `Gemma-4-31B-it @ 842da379` & `wc-spec-scale-cache` `269/29`)
- White Circle env `23ef9924...` (`unlinked: false`, 3 OrthTriad output policies live-linked, `$500` balance, `spent_micros=0`)
- **PI EXPLICITLY APPROVED & GREENLIT THIS PAID RUN** (`<=$60.88` Modal cap + `<=$345.00` HALO API cap).

## Hard Safety & Security Guardrails (ZERO EXCEPTIONS)
1. **MODAL PROFILE LOCK:** Target ONLY **`ahraz-arifuddin`** — NEVER `mlabs`! Verify `modal --profile ahraz-arifuddin app list` = `0` running BEFORE launch AND `0` running AFTER exit!
2. **ZERO SECRET LEAKS:** NEVER print, echo, log, or commit `chabi/halo.txt`, `chabi/meta.txt`, or Modal/HF tokens.
3. **ZERO CODE MUTATION / ZERO REPO CONTENTION:** Do NOT modify ANY git-tracked file in `wc-opti`, `wc-spec`, or `wc-showcase` (**NEVER touch `wc-showcase#1`!**). Write ALL logs/metrics/receipts exclusively to:
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v3/`
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V3_RECEIPT.md`
4. **H4 NO-CLAUDE:** Zero Claude usage.
5. **LOCAL HOST GUARD:** Heavy H200 run is strictly on Modal — do NOT load multi-GB checkpoints on local RTX 3080!

## Staged Live Execution Plan (Canary First -> Full Flagship #1!)
1. **Quick `$0` Pre-Launch Sanity (10s):**
   - Confirm `wc-opti` HEAD is `50f49176` (`dirty=0`) and `modal --profile ahraz-arifuddin app list` has `0` running tasks.
2. **Phase 1 — Live Canary (`--stage smoke-1h --live-modal --confirm-live-spend`):**
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v3/`.
   - Run `modal_halo_orthtriad_h200.py --stage smoke-1h --live-modal --confirm-live-spend` (check exact profile/flag syntax in `modal_halo_orthtriad_h200.py` first!) teeing secret-scrubbed output to `smoke_1h.log` using `NotificationTimeoutSeconds` (NEVER shell `sleep`!).
   - Verify `smoke-1h` mounts `/opti_vol`, `/hf_cache`, `/corpus_stage3` cleanly, loads `Gemma-4-31B-it` offline from `/hf_cache`, runs real HALO `v1.3.0` GRPO step(s) against White Circle env `23ef9924...` with real non-zero reward & billing telemetry, saves outputs to `/opti_vol`, and tears down cleanly (`0` running tasks)!
   - **FAIL-CLOSED GATE:** If `smoke-1h` exits non-zero or hits ANY runtime/API error, STOP IMMEDIATELY (`0` blind retries!), ensure `modal --profile ahraz-arifuddin app list` shows `0` running tasks, record exact redacted root cause & `$` spent in `LIVE_HALO_FLAGSHIP_V3_RECEIPT.md`, and report back!
3. **Phase 2 — Full Flagship #1 (`--stage flagship1-8h --live-modal --confirm-live-spend`):**
   - ONLY IF `smoke-1h` passed cleanly (`RC=0`, real live GRPO rewards, clean Modal + WC billing well within caps):
   - Launch `--stage flagship1-8h --live-modal --confirm-live-spend` under audited hard caps (`<=$60.88` total Modal spend including `smoke-1h`, `<=$345.00` total HALO API spend!), teeing secret-scrubbed output to `flagship1_8h.log` with `NotificationTimeoutSeconds`.
   - Monitor cleanly through completion (or budget/stop condition). Pull JSON metrics, `OrthTriad` firewall/eval scores, and checkpoint manifest paths from Modal volume (NEVER pull multi-GB weights into `expedition/`!).
4. **Mandatory Teardown & Receipt (`SOP-17`):**
   - Verify `modal --profile ahraz-arifuddin app list` AND `modal --profile mlabs app list` BOTH show `0` running containers!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V3_RECEIPT.md` with exact `smoke-1h` + `flagship1-8h` status, Modal app IDs, real Modal USD delta, real White Circle `spent_micros` USD delta, achieved GRPO/eval metrics, Modal volume checkpoint path, `apps=[]` proof, and SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
