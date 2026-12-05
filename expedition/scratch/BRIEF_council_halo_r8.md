# Blinded Tier-P1 Pareto Delta Pre-Spend Audit — HALO OrthTriad R8 (`wc-opti@6504f6ef`, `wc-spec@3f428625`)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — RL/HALO domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Delta R7 -> R8 ONLY — `$0.00` Spend, NEVER Launch Modal H200 or Paid HALO Runs!)
- Repos: `wc-opti` delta `b584848e..6504f6ef`; `wc-spec` delta `9d4545ec..3f428625`; `halo_client.py` (`f351e39f`); confirm `wc-showcase#1` untouched (`c027fc8a`).
- Fix Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/HALO_R8_FIX_RECEIPT.md` (`d27c44f4`)
- Preflight Blocker Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LIVE_HALO_FLAGSHIP_RECEIPT.md` (`a4a33c9b`)

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private`.
   - Run 2 distinct non-Claude Tier-P1 CLIs via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names in auditor prompts!
2. **Stage Blinded Delta Snapshot (`$HOME/.cache/aletheia-snaps/halo_triad_r8_audit/`):**
   - Stage exact R8 `git diff`s (`wc-opti` `b584848e..6504f6ef`, `wc-spec` `9d4545ec..3f428625`), modified files (`modal_halo_orthtriad_h200.py`, `halo_client.py`, test suites, sample JSONL rows), and `HALO_R8_FIX_RECEIPT.md` into a clean read-only snapshot (`chmod -R a-w`, 0 secrets, 0 `chabi/*`!).
   - Run independent `$0` host verification:
     - `3x -I -B` on R8 tests (including REAL `HaloArgumentParser(allow_extra_keys=False)` & REAL `render_prompt_completions` on both Flagship #1 AND Co-Entry #2!).
     - Read-only `modal --profile ahraz-arifuddin app list` (`apps=[]`), verify `mlabs` guard blocks non-`ahraz-arifuddin` profile fail-closed!
     - `aletheia audit-check --safety-scan --include-host-hygiene` PASS (`PYCACHE/LAKE/WEIGHTS=0`, `0` secrets).
3. **Adversarial Delta Focus (Hunt Any Remaining Runtime/Spend P0/P1 Bugs!):**
   - **B1 (`test_size: 0.1`):** Do ALL generated HALO YAML configs pass `HaloArgumentParser(allow_extra_keys=False)` with exact expected fields (model path on `/hf_cache`, dataset path on `/corpus_stage3/`, reward/policy env `23ef9924...`, max steps, budget cap)?
   - **B2 (`completions: list[list[dict]]`):** Are ALL dataset rows in both Flagship #1 (`269/29`) and Co-Entry #2 (`491/113`) strictly valid for HALO `v1.3.0` `render_prompt_completions` AND TRL/GRPO/SFT/DPO loaders?
   - **B3 (Blobs symlink verifier + `loom-hf-cache:ro` mount):** Could any symlink escape outside `<hub>/blobs/`, or could `loom-hf-cache:ro` fail when mounted on `ahraz-arifuddin` (check if `loom-hf-cache` actually exists on `ahraz-arifuddin` profile vs `mlabs`!! CRITICAL CHECK!!)?
   - **B4 (`ahraz-arifuddin` profile guard):** Verify `whitecircle-halo-api` secret, `wc-spec-scale-cache` volume, AND `loom-hf-cache` volume ALL exist on **`ahraz-arifuddin`** (read-only `modal --profile ahraz-arifuddin volume list` + `secret list`!).
   - **B5 + R7 P2s:** Verify all 6 R7 P2 fixes (`BOM/NUL` `LLM|`, strict `spent_micros`, `rem_timeout_s`, direct `snap_dir`, verifier `pass`, PDF stream-count) introduce zero regressions.
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/halo_triad_r8_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R8_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (exact P0/P1 file:line list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` with exact verdict, counts, SHA-256, `SNAP_GONE=1`, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
