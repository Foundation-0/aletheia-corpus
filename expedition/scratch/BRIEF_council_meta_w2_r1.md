# Blinded Tier-P1 Pareto Pre-Spend Audit — Meta API Wave-2 Batch Synthesizer (`$26.92 <= $28.00` Cap)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — ML/safety/synthesis domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Target: `$0.00` spend during audit — NEVER run `--live`, NEVER read `chabi/*`!)
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/` (`run_meta_wave2.py`, `test_meta_wave2.py`, `staged/` manifests & sample shards)
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_BUILD_RECEIPT.md`

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private` to verify active Tier-P1 pair.
   - Use 2 distinct non-Claude Tier-P1 families via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Stage Blinded Snapshot (`$HOME/.cache/aletheia-snaps/meta_wave2_r1_audit/`):**
   - Copy `run_meta_wave2.py`, `test_meta_wave2.py`, `META_WAVE2_BUILD_RECEIPT.md`, `staged/SHA256SUMS`, and representative sample JSONL lines (redacted/compact — 0 secrets, 0 `chabi` files!) into a clean read-only snapshot (`chmod -R a-w`).
   - Run independent host checks (`$0`): `3x -I -B` `test_meta_wave2.py`, `3x -I -B` `run_meta_wave2.py --dry-run`, `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene`.
3. **Adversarial Pre-Spend Audit Focus (Ask Both Blinded Auditors to Hunt P0/P1 Bugs):**
   - **Double-spend / retry / resume bugs:** Could a partial failure, timeout, Ctrl-C, or shard drift cause `state.json` to re-upload or double-submit an already-billed Meta `/v1/batches` job? Are atomic writes (`fsync` + `os.replace`) used BEFORE/AFTER every POST?
   - **Budget-cap bypasses:** Is worst-case cost computed via exact `Fraction` on real token counts + `max_completion_tokens` + real model prices (including reasoning/cached/system tokens and 0% batch discount)? Could a malformed JSONL line, huge prompt, or wrong model slug (`*-contributor`!) slip past the cap?
   - **API schema / live-crash bugs:** Does the batch JSONL format (`custom_id`, `method: POST`, `url: /v1/chat/completions`, `body` fields like `max_tokens` vs `max_completion_tokens`, `model` slugs, file upload multipart encoding, `completion_window`) strictly match `api.meta.ai/v1/batches` so we don't burn `$27` on malformed requests or empty completions?
   - **Secret & SSRF safety:** Could `chabi/meta.txt` leak into logs, exceptions, tracebacks, `state.json`, HTTP redirects, or non-`api.meta.ai` hosts? Check whitespace/BOM/symlink/`O_NOFOLLOW` handling.
   - **Data & verifier integrity:** Are Track A prompts strictly defensive (zero harmful content generation), and does Track B's Lean `4.36.0` `leanchecker --fresh` filter block `sorry`/`axiom`/`native_decide`/`ofReduceBool` spoofs?
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/meta_wave2_r1_audit/` cleanly (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R1_DEC05.md` and append a compact verdict entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (with exact P0/P1 file:line list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` with exact verdict, counts, SHA-256 of report, and `SNAP_GONE=1`, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
