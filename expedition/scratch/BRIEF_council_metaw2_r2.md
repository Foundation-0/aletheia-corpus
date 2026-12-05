# Blinded Tier-P1 Pareto Delta Pre-Spend Audit — Meta Wave-2 Batch Synth R2 (`$26.97 <= $28.00` Cap)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — ML/safety/synthesis domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Delta R1 -> R2 ONLY — `$0.00` Spend, NEVER pass `--live`, NEVER read `chabi/*`!)
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/` (`run_meta_wave2.py` `62a4ed36`, `test_meta_wave2.py` `dec0a747`, `staged/SHA256SUMS` `b922e506`)
- Prior R1 Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R1_DEC05.md` (`2 P0 | 7 P1 | 12 P2`)
- R2 Fix Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_R2_FIX_RECEIPT.md` (`a430d17e`)

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private`.
   - Run 2 distinct non-Claude Tier-P1 CLIs via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Stage Blinded Snapshot (`$HOME/.cache/aletheia-snaps/meta_wave2_r2_audit/`):**
   - Copy `run_meta_wave2.py`, `test_meta_wave2.py`, `META_WAVE2_R2_FIX_RECEIPT.md`, `staged/SHA256SUMS`, `staged/manifest.json`, and small representative JSONL samples (0 secrets, 0 `chabi/*`!) into a read-only snapshot (`chmod -R a-w`).
   - Run independent `$0` host checks: `3x -I -B` `test_meta_wave2.py` (`17/17`, `leanchecker --fresh RC=0`), `3x -I -B` `run_meta_wave2.py --dry-run` (`$26.969704 <= $28`), `SHA256SUMS` `14/14`, `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene`.
3. **Adversarial Delta Verification Focus:**
   - Verify **P0-1** (`fsync` + pre-POST `pending_submit` + paginated `GET /v1/batches` reconcile prevents crash double-POST) and **P0-2** (all remote/failed/expired/cancelled/pending states stay cap-charged and never auto-resubmit).
   - Verify **P1-1..P1-7** (`flock`, Track B `verified_static_only -> verified_lean_kernel`, `RC=1` on fail/zero-accept, bisecting `lake build` + calibrated `leanchecker --fresh`, multiline `: True` / `lean --json` / `whnf`, Track A `orth_triad_axes`/harm screen, key `=` parsing) AND **P2-1..12** closed with ZERO new P0/P1 regressions!
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/meta_wave2_r2_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R2_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (exact P0/P1 list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
