# LIVE LAUNCH: Meta Co-Entry #2 (`Muse-Glimmer-30B` OrthTriad FT — `$21.50 <= $28` Hard Cap)

You are an Aletheia live cloud launch & verification engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
**PRE-SPEND AUDIT CLEARED:** `council-halo-triad-r7` (`#6607`) returned UNANIMOUS **`CLEAR_FOR_LIVE_SPEND` (`0 P0 | 0 P1 | 6 P2`)** on `wc-opti @ b584848e` + `wc-spec @ 9d4545ec` + `halo_client.py`.
**PI EXPLICITLY APPROVED & GREENLIT THIS PAID RUN** (urgent Meta `~$93.37` credits expire `2026-12-09 15:00 PST`!).

## Hard Safety & Security Guardrails (ZERO EXCEPTIONS)
1. **ZERO SECRET LEAKS:** NEVER print, echo, log, commit, or write to any file any contents or substrings of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/chabi/meta.txt` or `chabi/halo.txt` (`LLM|...`, API keys, bearer tokens). Pass credentials strictly via the script's audited file/env path (`0600`).
2. **HARD BUDGET CAP (`$28.00` ceiling, `$21.50` target):** Confirm `launch_meta_ft_orthtriad.py` is configured with the audited `$28` hard cap BEFORE passing `--live`. NEVER raise the budget cap!
3. **ZERO CODE MUTATION / ZERO REPO CONTENTION:** Do NOT modify any git-tracked file in `wc-opti`, `wc-spec`, or `wc-showcase` (NEVER touch or merge `wc-showcase#1`!). Write ALL logs, telemetry, artifacts, and receipts exclusively to:
   - Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_meta_coentry/`
   - Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_COENTRY_RECEIPT.md`
4. **H4 NO-CLAUDE:** Zero Claude usage anywhere.
5. **LOCAL HOST GUARD:** This runs on Meta's cloud API — do NOT load multi-GB PyTorch checkpoints onto the local RTX 3080!

## Execution Plan
1. **Locate & Inspect Launcher (Read-Only, bounded slices):**
   - Locate `launch_meta_ft_orthtriad.py` (in `wc-opti` or `scratch/`) and confirm exact CLI flags, `--dry-run` behavior, `--output-dir`, and `--live` syntax.
   - Verify `wc-opti` HEAD is `b584848e` (clean git status) and run one quick `--dry-run` sanity check targeting `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_meta_coentry/` to verify exact command, model (`Muse-Glimmer-30B` / configured Meta FT target), dataset upload path, and `$28` hard cap.
2. **Fire `--live` Run Cleanly:**
   - Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_meta_coentry/`.
   - Launch `launch_meta_ft_orthtriad.py --live` writing full stdout/stderr (secret-scrubbed!) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/live_meta_coentry/run.log`.
   - Use long `NotificationTimeoutSeconds` (or clean polling via `schedule` if Meta FT is an async remote job — NEVER a shell `sleep` loop!).
   - If the Meta FT job launches asynchronously on Meta's servers and takes >30–60 min to complete, record the exact live Job ID, upload IDs, start timestamp, initial credit/spend status, and monitor through completion (or if it is a multi-hour remote async job with a clean resume/poll handle, verify the job reaches `RUNNING`/`QUEUED` cleanly, monitor initial checkpoints/progress, and if it finishes within the session wait for completion & pull final eval metrics + artifacts; if it is still healthy `RUNNING` after verifying progress, report the exact live job ID + monitor command cleanly!).
3. **Honest Failure Handling:**
   - If Meta's live API returns an actual error (e.g., model ID slug mismatch, quota/credit check error, API schema mismatch), STOP immediately (`0` blind retries that could double-spend!), capture the exact redacted error response (0 secrets!) in `LIVE_META_COENTRY_RECEIPT.md`, verify `0` duplicate active jobs on Meta API, and report clearly so we fix surgically.
4. **Receipt & Handoff (`SOP-17`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_META_COENTRY_RECEIPT.md` with: exact command (redacted), Meta Job ID(s), status, actual spend USD vs `$28` cap, remaining Meta credit (if API reports it), output artifact paths + SHA-256, and zero-leak check.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
