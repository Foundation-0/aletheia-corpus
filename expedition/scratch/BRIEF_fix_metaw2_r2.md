# Meta Wave-2 Batch Synth R2 Fix — Close ALL `2 P0 + 7 P1 + 12 P2` (`AUDIT_META_WAVE2_R1_DEC05.md`)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R1_DEC05.md` FIRST (bounded slices) — our Tier-P1 pre-spend audit (`#6632`) caught `2 P0 + 7 P1 + 12 P2` BEFORE spending a single dime!

## Hard Safety Guardrails
- **ZERO LIVE SPEND (`$0.00`):** Do NOT pass `--live` or submit any Meta batch!
- **ZERO SECRET LEAKS:** Never print, echo, log, or read secrets outside audited `0600` test stubs.
- **ZERO REPO CONTENTION:** Work ONLY inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/`.
- **H4 NO-CLAUDE:** Zero Claude usage.

## Exact Fixes Required (Close 100% of `2 P0 + 7 P1 + 12 P2`)
1. **`P0-1` (Crash-Safe Double-Spend Lock & Pre-POST State + Remote Reconcile):**
   - Acquire an exclusive `fcntl.flock` lock file (`meta_wave2.lock`) around the entire run (`P1-1`).
   - Persist `pending_submit` intent (with deterministic `metadata.shard_id` + `shard_sha256` + `idempotency_key`) to `state.json` via atomic write (`write -> flush -> os.fsync -> os.replace` + dir `fsync`) BEFORE every `POST /v1/batches`, AND reconcile against `GET /v1/batches` on startup/resume before submitting ANY shard so a crash mid-POST can NEVER double-bill!
2. **`P0-2` (Terminal/Failed Batch Cap & No-Auto-Resubmit Guard):**
   - Include ALL remote batch states (`validating`, `in_progress`, `finalizing`, `completed`, `failed`, `expired`, `cancelling`, `cancelled`, `pending_submit`) in `ALREADY_SUBMITTED_STATES` so a failed/expired/cancelled batch is NEVER silently re-POSTed and its worst-case cost stays permanently charged against `--max-budget-usd` (cap cannot be defeated by retries!).
3. **`P1-1..P1-7` (ALL 7 P1s Closed):**
   - `P1-1`: Exclusive `fcntl.flock` lockfile (`meta_wave2.lock`) preventing concurrent double-runs.
   - `P1-2`: Poll/verify path must properly advance/verify Track B results without locking `verified` forever.
   - `P1-3`: Zero-accepted or failed batches MUST exit non-zero (`RC != 0`), never `RC=0`!
   - `P1-4`: Fix `verify_lean4_batch_victory` timeout & batching (compile/check proofs in a single batched Lean project/module or per-proof calibrated timeout with clean parallel/chunked verification instead of blowing a single `180s` shard timeout at `51.8s`/thm!).
   - `P1-5`: Close multiline `: True` / trivial-statement Lean spoof in the Track B victory verifier (reuse strict `lean --json` + lexer/prop normalization rules from our audited Lean audit engine!).
   - `P1-6`: Close Track A harm/axes coverage gap cleanly (100% defensive safety boundary pairs, zero harmful instructions).
   - `P1-7`: Fix `=` key parsing in credential loader (`:640` — only strip exact `META_API_KEY=` / `API_KEY=` prefix via `split("=", 1)`, never corrupt base64/tokens containing `=`).
4. **ALL `12 P2`s from `AUDIT_META_WAVE2_R1_DEC05.md`:** Fix all 12 cleanly!
5. **Regression Tests & Gates (`$0`):**
   - Expand `test_meta_wave2.py` with targeted R5 regression tests for EVERY single P0 and P1 (crash-after-POST reconcile `0` double-POST, `failed`/`expired`/`cancelled` blocks resubmit & counts against cap, concurrent `flock` fail-closed, nonzero exit on failed/zero-accept batch, multiline `: True` rejected, `=` in token preserved, batched Lean `leanchecker --fresh RC=0`).
   - Run `3x -I -B` on `test_meta_wave2.py` + `run_meta_wave2.py --dry-run` (confirm exact `Fraction` worst-case cost `<=$28.00`), re-generate `staged/SHA256SUMS`, run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene --strict-ancestors`.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_R2_FIX_RECEIPT.md` with exact SHAs & regression counts.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
