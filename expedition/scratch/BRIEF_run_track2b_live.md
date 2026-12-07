# LIVE HF JOBS LAUNCH: Track 2B `.slqw v5` Converged Core-8F Rollout (`$25.04` Net Reuse Cap)

You are an Aletheia live cloud launch & verification engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**UNANIMOUS `CLEAR_FOR_LIVE_SPEND (0 P0 | 0 P1 | 3 P2)` (`#6667`):**
- Audited branch: `Moissanite-Labs/sili-vertical @ feat/track2b-v5-adapters @ 7471182ffb2bc024ed3f28508b47710bf6b2a519`
- Audited synced runner & plan: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/`
- Audited Core-8F reuse net budget: **`5007/200` = `$25.035` (`<= $29.99` hard cap)** out of `~$149.39` HF credits (reusing live `SilInkling-2.0` `$0` + `[BLINDED PASS]` `SiliGoedel-V3` `$0`!).
- **PI EXPLICITLY APPROVED & GREENLIT THIS PAID RUN** (HF credits NOVEL USE ONLY — 6 converged `.slqw v5` + `A1..A4` multi-family 8 GB quantizations!).

## Hard Safety & Security Guardrails (ZERO EXCEPTIONS)
1. **ZERO SECRET LEAKS:** Never print, echo, log, or commit HF tokens (`hf_*`). Use existing `hf` CLI / `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` auth cleanly.
2. **ZERO LOCAL WEIGHT DOWNLOADS INTO `expedition/` (`WEIGHTS=0`):** All model downloading & `.slqw v5` packing happens strictly on Hugging Face Jobs cloud hardware! Never download multi-GB `.safetensors` or `.slqw` files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!
3. **ZERO CODE MUTATION:** Do NOT modify git-tracked files in `Moissanite-Labs/sili-vertical` or `scratch/track2b_v2/`! Write ALL live logs, job IDs, manifests, and receipts exclusively to:
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_track2b_v5/`
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_TRACK2B_V5_RECEIPT.md`
4. **MANDATORY ORPHAN-JOB TEARDOWN:** Before finishing (PASS, partial, or fail), verify `hf jobs ps` shows **`0` active/running jobs** from this run! Cancel any stuck/failed job cleanly!
5. **H4 NO-CLAUDE:** Zero Claude usage.

## Staged Live Execution Plan (Canary First -> Remaining 5 Core-8F Models!)
1. **Quick `$0` Pre-Launch Sanity (15s):**
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/hf_jobs_v2_plan.py` CLI flags & exact Core-8F reuse model list (bounded slice).
   - Verify `hf auth whoami` (`ahrazzle`, `orgs=M-Labs`) and `hf jobs ps` (`0` active jobs).
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_track2b_v5/`.
2. **Phase 1 — Canary Model #1 (Cheapest/Fastest Fresh Spec, e.g., `gpt-oss-20b` `~$3.30`):**
   - Launch ONLY the single cheapest fresh Core-8F model FIRST using the audited runner (`--live` / exact audited launch command from `hf_jobs_v2_plan.py`, verifying private target/staging repo + `apros` model card + `0` internal IDs!).
   - Monitor job completion cleanly (use `NotificationTimeoutSeconds` or `schedule` — NEVER shell `sleep` loops!).
   - Verify job exits `COMPLETED` (`RC=0`), uploads `.slqw v5` + manifest + SHA-256 + `apros` README cleanly to HF Hub, passes packer SQNR floors, and leaves `0` active jobs!
   - **FAIL-CLOSED GATE:** If Canary #1 fails on HF Jobs (image/dep/auth/OOM/O_NOFOLLOW/quota error), STOP IMMEDIATELY (`0` blind retries, do NOT launch the other 5 models!), verify `hf jobs ps` = `0`, capture exact redacted logs & exact USD spent in `LIVE_TRACK2B_V5_RECEIPT.md`, and report back!
3. **Phase 2 — Remaining Fresh Core-8F Models (ONLY IF Canary #1 PASSED Cleanly!):**
   - Execute the remaining 5 fresh Core-8F models in ascending cost order (skipping already-live `SilInkling-2.0` & `SiliGoedel-V3` per the audited `$25.04` reuse plan!):
     - `Devstral-24B`
     - `Nemotron-3.5-30B`
     - `Muse-Glimmer-30B`
     - `Gemma-4-31B-it`
     - `SiliQwen-4 v2` (Stage-1 pack + `cpu-basic` Stage-2 full-`codec_histogram` SQNR verify & promote!)
   - Stay strictly within the audited `$25.04` (`<= $29.99` hard cap) budget! If any model hits a hard error, record it cleanly, cancel any orphan job, and do NOT burn retries blindly.
   - Note on visibility (`SOP-11b` / `SOP-13`): Keep newly produced repos in their audited staged/private state (or verify every public-destined README has `0` internal IDs & valid `apros` card) and record exact HF repo URLs + commit SHAs + SQNR tables!
4. **Teardown & Receipt (`SOP-17`):**
   - Confirm `hf jobs ps` shows **`0` active jobs**!
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_TRACK2B_V5_RECEIPT.md` with: per-model HF Job ID, hardware, wall time, exact USD spend (and cumulative sum vs `$25.04` / `$29.99`), HF repo URL + commit SHA, SQNR min/mean + `.slqw v5` size GiB, `hf jobs ps = 0` proof, and SHA-256.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
