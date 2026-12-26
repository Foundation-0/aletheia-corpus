# CONFIRMED: SUBMIT ONE JOB NOW — Track 3 Wave 5 Live HF `l4x1` Execution & `Moissanite-Labs/hone#24` Push

**EXPLICIT AUTHORIZATION:**
- **SUBMIT ONE JOB NOW.** The Principal Investigator has explicitly pre-approved Hugging Face GPU compute spend (budget ceiling `$0.20`, `1` attempt, `l4x1`, `15m` timeout, no retry, zero local checkpoint downloads).
- **PUSH `Moissanite-Labs/hone#24` NOW.** Pushing verified, audited commits to our public organization PR `Moissanite-Labs/hone#24` is explicitly authorized under our build-in-public PR workflow.
- **Do NOT pause to ask for confirmation.** Execute end-to-end and return the final receipt.

## Exact Steps
1. Use your already CPU-preflight-passed Wave 5 Block-8 Cholesky/LDLQ launcher and spec in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live` (spec SHA256 `994633b3a5b05d73c90b34d9d7244c2ed5829fba4e927a2985d1c9f3a3ae017b`). Do NOT re-run the synthetic CPU preflight unless needed.
2. Submit **exactly one** HF `l4x1` job (`1` attempt, `15m` timeout, `$0.20` compute ceiling, NO retries if it fails; zero local model downloads — everything runs remotely inside the HF job).
3. Monitor the remote HF job to completion, download/save the full stdout log and structured JSON result into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/`.
4. Extract exact metrics across EVERY arm (WikiText-2 `8,192` targets, `SmolLM2-360M`):
   - `FP16` baseline
   - `Uniform INT2 + FWHT + LDLQ`
   - `Ternary + FWHT + LDLQ`
   - `Rect-E8 + FWHT + LDLQ`
   - `Shifted E8P16 + FWHT + PC-WSC + Block-8 LDLQ` across all tested damping values (`a=0`, `a=0.01`, `a=0.15`, etc.)
   - Exact PPL, KL divergence vs FP16, top-1 token agreement, quantization wall-clock seconds, real NVML telemetry (`nvml_avg_power_w`, `energy_wh_run`, `energy_j_per_tok`), GPU seconds, and USD cost.
5. Evaluate the live kill gate honestly (`PASS`, `PARTIAL`, or `FALSIFIED` — zero spin).
6. Update the existing local `Moissanite-Labs/hone` PR #24 worktree (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_w5_hone`, which already has Wave 4b audited & committed at `a6779f67dbbc8786ff4abc9ba694bac816648da9`) with the Wave 5 live experimental tables, NVML telemetry, and honest verdict in clean, crisp prose (no stock filler, no internal track/SOP/ticket IDs, no absolute `[REDACTED_SECRET:unix_home_path]` paths, `WEIGHTS=0`).
7. Run `$HOME/.local/bin/aletheia audit-check` on the updated PR files (must pass cleanly with `0` leaks/host paths), commit, and **push** to the `Moissanite-Labs/hone#24` PR branch (pushing both Wave 4b + Wave 5 commits).
8. Write a compact `<= 25`-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_w5_ldlq_hf_live_receipt.txt` containing:
   - HF job ID, GPU runtime (s), exact estimated USD cost, real NVML `avg_power_w` & `energy_wh_run`
   - Exact PPL / KL / top-1 / quant-time table for every tested arm
   - Explicit kill-gate verdict + comparison against Wave 4b (`5,406.3` PPL without LDLQ)
   - Pushed `Moissanite-Labs/hone#24` commit SHA + `aletheia audit-check` verdict
   - If the HF job errors or hits timeout, save the full HF job log, report the exact failure line (do NOT retry), still push the already-audited Wave 4b commit (`a6779f67...`) to `Moissanite-Labs/hone#24` if clean, and write the failure diagnosis to the receipt.
