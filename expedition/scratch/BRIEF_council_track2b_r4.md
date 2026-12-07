# Blinded Tier-P1 Pareto Delta Pre-Spend Audit — Track 2B `.slqw v5` R4 (`$25.04` Net Core-8F / `$29.99` Cap)

You are `@council-router` (`$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`).
Follow **SOP-11**, **H4 (ZERO Claude — quantization/inference domain!)**, and **Zero-Waste Pareto Model Selection** (`scripts/select_pareto_model.py`).

## Scope (Delta R3 -> R4, `$0.00` Spend — NEVER Launch HF Jobs!)
- Repo & Branch: `Moissanite-Labs/sili-vertical` branch `feat/track2b-v5-adapters @ 8986f459a727245b8feb32db29441277cb008cb7` (confirm `main @ d092a47b` untouched!)
- Synced Runner & Plan: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track2b_v2/`
- Prior R3 Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R3_DEC05.md` (`0 P0 | 2 P1 | 6 P2`)
- R4 Fix Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/TRACK2B_R4_FIX_RECEIPT.md` (`2e517fc2`)

## Mandatory Execution Steps
1. **Pareto Model Selection (`H4` 0-Claude, Tier-P1 Workhorses):**
   - Run `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --task audit --domain rl --private`.
   - Run 2 independent non-Claude Tier-P1 CLIs via `scripts/ext_worker_run.py` (fail-closed `rc=2`):
     - **Auditor 1:** `hermes` (`deepseek/deepseek-v4.1-flash-1017`, read-only snapshot)
     - **Auditor 2:** `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`, parallel `read_file`-only, `0` bash)
   - Remember **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside auditor prompts!
2. **Stage Blinded Delta Snapshot (`$HOME/.cache/aletheia-snaps/track2b_r4_audit/`):**
   - Stage the R4 diff (`b2fbfe39..8986f459`), all 4 modified files, `scratch/track2b_v2/` runner & card templates, and `TRACK2B_R4_FIX_RECEIPT.md` into a clean read-only snapshot (`chmod -R a-w`, 0 secrets, 0 weights).
   - Run independent `$0` host verification: `ASan+UBSan`, `sass-audit` (`26/26 <= 48`, `LDL/STL=0`), `3x -I -B` tests, `4/4` dry-run checks, and `aletheia audit-check --safety-scan --include-host-hygiene` (confirming `0` internal IDs in all `10x` public HF model card templates!).
3. **Adversarial Delta Verification Focus:**
   - **Verify `P1-1` closed 100%:** Confirm zero surrogate NLL/PPL code or claims remain anywhere in Stage-2, READMEs, manifests, or HF model cards; confirm `cpu-basic` Stage-2 genuinely runs end-to-end on CPU without importing CUDA/GPU-only paths or burning GPU dollars; confirm `NOT_RUN_IN_STAGE2` is honest (`Law 4`) and all `10x` model card templates have `0` internal IDs (`SOP-13`/`SOP-24`).
   - **Verify `P1-2` closed 100%:** Audit `CrossShardScaleResolver` for symlink-escape bugs, eviction races (evicting a shared scale shard still needed by a later tensor!), missing scale errors (`UNSCALED_U8_WEIGHT`), peak disk blowup on HF Jobs, and bidirectional weight/scale orderings.
   - **Verify `P2-1..6` closed cleanly** (`expand_plan_command_argv`, `upload_started` Stage-1 preservation, hybrid `moe_intermediate_size`, `22` `_STRIP_PREFIXES`, `torch+safetensors` check, NVFP4 parity + `LORA_UNSUPPORTED_TARGET`) and hunt for ANY new P0/P1 regressions introduced in `+1272/-799`!
   - **Verify Budget & Reuse Math:** Confirm exact `Fraction` caps (`Core-8F=$29.99`, `Full-10=$39.61`, `Core-8F reuse net=$25.04`), fail-closed HF Job abort/cancel wiring, and zero double-launch risk.
4. **Cleanup & Verdict Report (`SOP-11`, `SOP-17`):**
   - Remove `$HOME/.cache/aletheia-snaps/track2b_r4_audit/` (`chmod -R u+w`, `rm -rf`, verify `SNAP_GONE=1`).
   - Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_TRACK2B_V5_R4_DEC05.md` and append compact entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Classify strictly as **`CLEAR_FOR_LIVE_SPEND`** (iff `0 P0 | 0 P1`) or **`BLOCK_SPEND`** (with exact P0/P1 file:line list).
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` with verdict, counts, report SHA-256, and `SNAP_GONE=1`, then immediately call `swarm_wait`. Zero `tool_calls=[]`!
