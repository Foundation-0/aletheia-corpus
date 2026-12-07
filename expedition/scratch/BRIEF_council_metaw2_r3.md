# Blinded Tier-P1 Pareto Final Delta Audit — Meta Wave-2 Batch Synth R3 (`$26.97 <= $28.00` Cap)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — ML/safety/synthesis domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Delta R2 -> R3 ONLY — `$0.00` Spend, NEVER pass `--live`, NEVER read `chabi/*`!)
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/` (`run_meta_wave2.py` `715059e9`, `test_meta_wave2.py` `59e7d0e4`, `staged/SHA256SUMS` `b922e506`)
- Prior R2 Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R2_DEC05.md` (`0 P0 | 2 P1 | 9 P2`, `vibe` already `0|0|0`!)
- R3 Fix Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_R3_FIX_RECEIPT.md` (`92de28eb`)

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private`.
   - Run 2 distinct non-Claude Tier-P1 CLIs via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Stage Blinded Snapshot (`$HOME/.cache/aletheia-snaps/meta_wave2_r3_audit/`):**
   - Copy `run_meta_wave2.py`, `test_meta_wave2.py`, `META_WAVE2_R3_FIX_RECEIPT.md`, `staged/SHA256SUMS`, `staged/manifest.json` (0 secrets, 0 `chabi/*`!) into a read-only snapshot (`chmod -R a-w`).
   - Run independent `$0` host checks: `3x -I -B` `test_meta_wave2.py` (`17/17`, live `leanchecker --fresh RC=0`), `3x -I -B` `run_meta_wave2.py --dry-run` (`$26.969704 <= $28`), `SHA256SUMS` `14/14`, `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene`.
3. **Adversarial Delta Verification Focus:**
   - Confirm **`P1-1` (`isInternalAuxThm` naming spoof)** is 100% closed (`ERR_LEAN_RESERVED_INTERNAL_NAME` + unconditional `whnf`/`isDefEq` audit of every source-declared theorem `>=1`, `0` bypasses).
   - Confirm **`P1-2` (duplicate `record_id` keying)** is 100% closed (strict unique row-index keying + fail-closed `ERR_DUPLICATE_RECORD_ID` across Track A/B).
   - Confirm **`P2-1..9`** closed cleanly with ZERO new P0/P1 regressions!
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/meta_wave2_r3_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R3_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (exact P0/P1 list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` with exact verdict, counts, report SHA-256, and `SNAP_GONE=1`, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
