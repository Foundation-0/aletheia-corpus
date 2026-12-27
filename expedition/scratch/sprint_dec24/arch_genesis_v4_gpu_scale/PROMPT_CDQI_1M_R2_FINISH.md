You are completing the final evaluation & synthesis phase of `CDQI 1M R2` (`gpu_run_r2/`).

All 12 training runs ALREADY COMPLETED and saved their temporary checkpoints in `/tmp/cdqi-r2.y1sGlgBB/`.
`qwen4_hd_370.eval.json` and `qwen4_hd_371.eval.json` ALREADY completed.

Your fast finish mission (target <=6 minutes total):
1. Inspect `gpu_run_r2/evaluate.py`, `gpu_run_r2/guard.sh`, `/tmp/cdqi-r2.y1sGlgBB/`, and all existing `gpu_run_r2/*.eval.json` files.
2. Run `gpu_run_r2/evaluate.py` (via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`, checking `POST_EXIT_VRAM_MIB < 50` after each run) ONLY for the remaining unevaluated checkpoints in `/tmp/cdqi-r2.y1sGlgBB/` (do NOT re-train anything and do NOT re-run `qwen4_hd_370` or `qwen4_hd_371` if their `.eval.json` files are complete and valid!).
3. Once ALL checkpoints are evaluated:
   - Regenerate `gpu_run_r2/curves.svg` if needed, compile a single clean `gpu_run_r2/SUMMARY_R2.json` containing the full equal-fit comparison across ALL architectures (`cdqi`, `qwen4_hd`, `no_csot`, `no_delay`, `llama_rope`, `alibi`, seeds `370` & `371`):
     * fit step / tokens-to-fit (`non_state_macro@128 >= 0.90`) and grokking ratio vs CDQI,
     * OOD `non_state_macro` & 4-task macro across `L = 128, 512, 1024, 2048`,
     * 32-query key-ID-free PCA `WD-CSD` metrics,
     * ANE `Q15.16` stress-test overflow row counts & max-abs bounds,
     * `W4-H64` and `IH-4` PTQ deltas at `L = 2048` (and `128`),
     * NVML uncontrolled laptop telemetry (`energy_power_status: UNCONTROLLED_LAPTOP_NOT_CLAIMED`).
   - Run `gpu_run_r2/hashes.py` / generate sorted `gpu_run_r2/SHA256SUMS_R2` and verify `sha256sum -c SHA256SUMS_R2`.
   - Verify 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on summary/analysis scripts (`PYTHONDONTWRITEBYTECODE=1`, zero bare `assert`s).
   - Delete `/tmp/cdqi-r2.y1sGlgBB/` temporary weights AFTER all `.eval.json` files and `SUMMARY_R2.json` are verified, confirm `WEIGHTS=0` in `expedition/`, and confirm `nvidia-smi` VRAM `< 50 MiB`.
4. Write `$HOME/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/FINDINGS_CDQI_1M_R2.md` (`<=35` lines) with exact tables, honest findings (including where `qwen4_hd` is strong at `L=2048` and where `cdqi` wins on tokens-to-fit, Q15.16 overflow, W4-H64/IH-4 PTQ, or WD-CSD!), and SHA-256 verification status.
