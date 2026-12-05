# LIVE MODAL H200 LAUNCH: HALO Flagship #1 (`Gemma-4-31B-it` `OrthTriad` + `J_q-CISPO` + Lean `Oracle-Lock`)

You are an Aletheia live cloud launch & verification engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**AUDIT CLEARED (`#6640`):** `council-halo-r8` verified **`wc-opti @ 6504f6ef` + `halo_client.py` (`f351e39f`) + Modal `ahraz-arifuddin` (`$212` credit) + `loom-hf-cache` (`Gemma-4-31B-it @ 842da379`) + `wc-spec-scale-cache` (`269/29`) + `whitecircle-halo-api` + White Circle `unlinked: false` (3 OrthTriad policies linked)** at **`0 P0 | 0 P1` (`CLEAR_FOR_LIVE_SPEND`)**!
**PI EXPLICITLY APPROVED & GREENLIT THIS PAID RUN** (HALO deadline `2026-12-13`, `$60.88/$212` Modal cap + `$345/$500` HALO API cap).

## Hard Safety & Security Guardrails (ZERO EXCEPTIONS)
1. **MODAL PROFILE LOCK:** Target ONLY **`ahraz-arifuddin`** (`$212` balance) — NEVER `mlabs` (`$4.57`)! Confirm `modal --profile ahraz-arifuddin app list` = `0` BEFORE launch and `0` AFTER exit!
2. **ZERO SECRET LEAKS:** NEVER print, echo, log, or commit `chabi/halo.txt`, `chabi/meta.txt`, or Modal/HF tokens.
3. **ZERO CODE MUTATION / ZERO REPO CONTENTION:** Do NOT modify ANY file in `wc-opti`, `wc-spec`, or `wc-showcase` (NEVER touch `wc-showcase#1`!). Write ALL logs, receipts, and downloaded checkpoints/metrics exclusively to:
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v2/`
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V2_RECEIPT.md`
4. **H4 NO-CLAUDE:** Zero Claude usage.
5. **LOCAL HOST GUARD:** Runs on Modal H200 — do NOT load multi-GB checkpoints onto local RTX 3080!

## Staged Live Execution Plan (Canary First -> Full Flagship!)
1. **Quick `$0` Pre-Launch Sanity (10 sec):**
   - Verify `wc-opti` HEAD is `6504f6ef` (clean `git status`), `modal --profile ahraz-arifuddin app list` shows `0` running apps, and confirm exact `--live-modal` CLI flags in `modal_halo_orthtriad_h200.py` (bounded slice).
2. **Phase 1 — Live Canary (`--stage smoke-1h --live-modal --confirm-live-spend`):**
   - Run the audited `smoke-1h` stage FIRST on Modal H200 (`ahraz-arifuddin`), teeing secret-scrubbed output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v2/smoke_1h.log` (use `NotificationTimeoutSeconds`, NEVER shell `sleep`!).
   - Verify `smoke-1h` completes cleanly (`RC=0`), actually loads `Gemma-4-31B-it` offline from `/hf_cache`, runs live HALO `v1.3.0` GRPO steps against White Circle env `23ef9924...` with real non-zero reward signals & valid `spent_micros` telemetry, saves checkpoint/metrics to Modal volume, and tears down to `apps=[]`!
   - **FAIL-CLOSED GATE:** If `smoke-1h` crashes, hits an unexpected runtime/API error, or returns `0` reward / `unlinked` policy error, STOP IMMEDIATELY (`0` blind retries!), ensure `modal --profile ahraz-arifuddin app list` = `0`, log the exact redacted failure & exact `$` spent in `LIVE_HALO_FLAGSHIP_V2_RECEIPT.md`, and report back!
3. **Phase 2 — Full Flagship #1 (`--stage flagship1-8h --live-modal --confirm-live-spend`):**
   - ONLY IF `smoke-1h` succeeded cleanly (`RC=0`, valid live GRPO rewards, clean billing well within caps):
   - Launch `--stage flagship1-8h --live-modal --confirm-live-spend` under the audited hard caps (`<=$60.88` total Modal spend including `smoke-1h`, `<=$345.00` total HALO API spend!), teeing secret-scrubbed output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v2/flagship1_8h.log` with `NotificationTimeoutSeconds`.
   - Monitor cleanly through completion (or cap/early-stop). Pull final eval metrics, `OrthTriad` firewall scores, Lean `38/38 []` `Oracle-Lock` receipts, and saved checkpoint path/metadata from Modal volume into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship_v2/` (do NOT pull multi-GB model weights into `expedition/` — pull ONLY JSON metrics/logs/manifests, keeping weights on Modal volume or `$HOME/hf-releases/` if needed!).
4. **Mandatory Teardown & Receipt (`SOP-17`):**
   - Run `modal --profile ahraz-arifuddin app list` AND `modal --profile mlabs app list` — confirm BOTH show `0` active containers!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_V2_RECEIPT.md` with: exact `smoke-1h` + `flagship1-8h` status, Modal app IDs, real Modal USD spend, real White Circle HALO USD spend (`credit_summary` before/after), achieved GRPO/eval/OrthTriad metrics, Modal volume checkpoint path, `apps=[]` teardown proof, and SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
