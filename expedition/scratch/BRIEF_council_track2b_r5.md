# Blinded Tier-P1 Pareto Final Delta Audit — Track 2B `.slqw v5` R5 (`feat/track2b-v5-adapters @ bb3be76c`)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — quantization/inference domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Tiny Delta R4 -> R5 ONLY — `$0.00` Spend, NEVER Launch HF Jobs!)
- Repo & Branch: `Moissanite-Labs/sili-vertical` branch `feat/track2b-v5-adapters` delta `8986f459..bb3be76c` (`main @ d092a47b` untouched!)
- Synced Runner & Plan: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/`
- Prior R4 Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R4_DEC05.md` (`0 P0 | 1 P1 | 9 P2`, `vibe` already `0|0|0`!)
- R5 Fix Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/TRACK2B_R5_FIX_RECEIPT.md` (`abaf7b4c`)

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private`.
   - Run 2 distinct non-Claude Tier-P1 CLIs via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Stage Blinded Delta Snapshot (`$HOME/.cache/aletheia-snaps/track2b_r5_audit/`):**
   - Copy R5 `git diff` (`8986f459..bb3be76c`), `v5_hf_packer.py`, `converged_v2_packer.py`, `hf_jobs_v2_plan.py`, `TRACK2B_R5_FIX_RECEIPT.md`, and representative rendered model card templates into a read-only snapshot (`chmod -R a-w`, 0 secrets, 0 weights).
   - Run independent `$0` host verification: `ASan+UBSan`, `sass-audit` (`26/26 <= 48`, `LDL/STL=0`), `3x -I -B` tests (including `-0.4683 dB`/`NaN`/`0` tensor fail-closed SQNR gate test!), `4/4` dry-run `38/38 RC=0`, `audit-check --safety-scan --include-host-hygiene` PASS.
3. **Adversarial Delta Focus:**
   - Confirm **`P1-1` CLOSED 100%:** calibrated per-codec SQNR floors (`D4*=6`, `D4=8`, `E8=14`, `MXFP8=20`, `FP32=60 dB`), `-0.4683`/`NaN`/`inf`/`0` tensors fail closed & preserve `staging_repo` without promoting `target_repo`, conditional card prose strictly honest (`9/10` `NOT_RUN`, S1 Qwen `PENDING_STAGE2`, S2 post-gate, `0` internal IDs).
   - Confirm **`P2-1..9` CLOSED cleanly** with ZERO new P0/P1 regressions!
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/track2b_r5_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R5_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (exact P0/P1 list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` with exact verdict, counts, SHA-256, and `SNAP_GONE=1`, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
