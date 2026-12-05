# LIVE LAUNCH: HALO Flagship #1 (`Gemma-4-31B-it` `J_q-CISPO` + `OrthTriad` + Lean `Oracle-Lock`)

You are an Aletheia live cloud launch & verification engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**PRE-SPEND AUDIT CLEARED:** `council-halo-triad-r7` (`#6607`) returned UNANIMOUS **`CLEAR_FOR_LIVE_SPEND` (`0 P0 | 0 P1 | 6 P2`)** on `wc-opti @ b584848e` + `wc-spec @ 9d4545ec` + `halo_client.py`.
**PI EXPLICITLY APPROVED & GREENLIT THIS PAID RUN** (HALO deadline `2026-12-13`, `$60.88/$212` Modal credits + `$345/$500` HALO API).

## Hard Safety & Security Guardrails (ZERO EXCEPTIONS)
1. **ZERO SECRET LEAKS:** NEVER print, echo, log, commit, or write to any file any contents or substrings of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/chabi/halo.txt`, `chabi/meta.txt`, or Modal/HF tokens. Note `HaloClient` rejects `LLM|` fail-closed (`0` HTTP).
2. **HARD BUDGET CAPS (`$60.88` Modal cap, `$345.00` HALO API cap):** Confirm exact audited budget-cap env vars / CLI flags BEFORE launching `--live`. NEVER raise caps! Verify `HALO_MAX_BUDGET_USD` and Modal timeout/guard settings are active!
3. **MANDATORY CLOUD TEARDOWN GUARANTEE:** Before finishing (whether PASS, partial, or error), verify `modal app list` shows `0` orphaned/lingering containers from this run! Never leave an idle H200 container burning Modal credits!
4. **ZERO CODE MUTATION / ZERO REPO CONTENTION:** Do NOT modify git-tracked files in `wc-opti`, `wc-spec`, or `wc-showcase` (**NEVER touch or merge `wc-showcase#1`!**). Write ALL logs, receipts, and downloaded artifacts exclusively to:
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship/`
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_RECEIPT.md`
5. **H4 NO-CLAUDE:** Zero Claude usage anywhere.
6. **LOCAL HOST GUARD:** Heavy training/eval runs strictly on Modal H200 — do NOT load multi-GB PyTorch checkpoints onto the local RTX 3080!

## Execution Plan
1. **Locate & Verify Audited Entrypoint (Read-Only, bounded slices):**
   - Locate `modal_halo_orthtriad_h200.py` (in `wc-opti`) and verify `wc-opti` HEAD is `b584848e` and `wc-spec` HEAD is `9d4545ec`.
   - Inspect exact CLI flags, budget-cap flags, Modal volume/secret names (`modal secret list`, `modal volume list` — metadata only, 0 secret values!), and run one fast `--dry-run` / preflight check confirming:
     - `Gemma-4-31B-it` HF cache / Modal volume staging path
     - HALO API connectivity / credit summary (`chabi/halo.txt` ONLY — never `meta.txt`!)
     - Exact Modal budget cap (`<=$60.88`) & HALO API budget cap (`<=$345.00`)
     - Lean `4.36.0` `38/38 []` `Oracle-Lock` wiring
2. **Execute Phased Live Run (Smart Staged Gate!):**
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship/`.
   - If the launcher supports a fast live smoke/canary stage (e.g., 1 small batch / stage-1 verify costing `<$2`) before full H200 RL/eval rollout, confirm stage-1 metrics & billing telemetry are clean BEFORE letting full rollout run; otherwise execute the audited `--live` pipeline cleanly with full tee logging to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_halo_flagship/run.log` (secret-scrubbed!).
   - Use `NotificationTimeoutSeconds` on backgrounded `run_command` (NEVER shell `sleep` loops!). Monitor progress cleanly until completion or budget/stop condition.
3. **Honest Failure Handling (ZERO Blind Double-Spend!):**
   - If Modal or HALO API returns a hard runtime error (auth, secret missing, quota, OOM, image build error), STOP immediately (`0` blind retries!), verify `modal app list` shows `0` running apps, save the redacted diagnostic log in `LIVE_HALO_FLAGSHIP_RECEIPT.md`, and report exact root cause + spend so we patch surgically.
4. **Teardown & Receipt (`SOP-17`):**
   - Verify `modal app list` = `0` running containers from this run!
   - Record exact Modal spend USD, HALO API spend USD (`credit_summary` before/after), achieved HALO scores / `OrthTriad` metrics / Lean `Oracle-Lock` pass rates, checkpoint paths / Modal volume refs, and SHA-256 of `LIVE_HALO_FLAGSHIP_RECEIPT.md`.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
