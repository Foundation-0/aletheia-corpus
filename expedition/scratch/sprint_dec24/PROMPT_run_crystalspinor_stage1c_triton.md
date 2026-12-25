# CrystalSpinor-0 Stage-1C — Fused Triton Kernels & Converged RTX 3080 Benchmark

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
Your mission: implement ALL 4 surgical fixes diagnosed in `SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1B.md`, verify exact mathematical/autograd parity + zero NaNs/saturations, and run the full converged 15-run RTX 3080 Stage-1C campaign (`$0` cloud spend).

## 0. Mandatory First Reads
Read in full before coding:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/SOP27_WHY_PEEL_CRYSTALSPINOR_V0_STAGE1B.md` (especially §3 surgical Stage-1C spec and exact formulas/bounds).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/crystalspinor_model_v1b.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/run_stage1b_rtx3080.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/STAGE1B_VERDICT.json`

## 1. Environment & Safety Rules (NON-NEGOTIABLE)
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (Triton 3.9.0, PyTorch 2.15.0+cu132, RTX 3080 8 GiB VRAM).
- **ALL GPU executions MUST be wrapped with:**
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES=0 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds <N> -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- **WEIGHTS=0 in `expedition/`**: NEVER leave `.pt`/`.pth`/`.safetensors`/`.bin` weight files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`. Use `/tmp/crystalspinor_stage1c_tmp` if temporary checkpoints are needed and delete them before finishing.
- **0 bare `assert`s** in production/verification scripts (use explicit `if not cond: raise RuntimeError(...)` so `-I -O -B` parity holds!).
- **Strict GPU teardown**: Initialize `cuda:0` before `reset_peak_memory_stats`, collect real NVML metrics (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), free tensors + `gc.collect()` + `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0` and NVML `<50 MiB`.
- **ZERO Lean builds**, **ZERO git pushes/PRs**, **ZERO cloud spend**.

## 2. The 4 Surgical Stage-1C Upgrades (Implement All 4!)
1. **Fused Triton Kernels (`triton_crystalspinor_kernels.py`):**
   - `pcs_wy_scan_triton`: Single fused Triton kernel using `tl.associative_scan` on the `2x2` complex `SL(2,C)` transfer matrices in registers (zero external cuBLAS `bmm` launches!) with a verified custom `torch.autograd.Function` reverse-mode backward pass (exact adjoint scan in registers — NO Python loop over `T` and NO cuBLAS `bmm` in fwd OR bwd!).
   - `ewald_delta_triton`: Fused Triton kernel keeping the `32x32` state matrix `M_c` (6 KiB / 4 KiB fp32) in SRAM/registers across the sequence scan (fwd + exact custom backward, zero per-step launch overhead).
   - Keep `torch.compile` optional/clean around non-Triton glue only if it measurably speeds up without stalling compile time; verify kernel launch efficiency directly!
2. **Batch & Memory Efficiency (`BATCH=MICRO=32`, `T=256`, `4x` OOD `T=1024`):**
   - Eliminate the `MICRO=4` 8x launch fragmentation that collapsed Stage-1B `L1` to `2,650.88 tok/s`.
   - Target `>=120K-220K tok/s` (minimum acceptable `>=60K tok/s`) and peak VRAM `<=2.5 GiB` on RTX 3080.
3. **Exact Numerical & Quantization Fixes:**
   - **Zero FTZ NaNs (`L4` & all variants):** Replace `1e-38` eps with `1e-30` (strictly above `FLT_MIN = 2^-126 ~ 1.175e-38`) + explicit zero-spinor guard so Triton `sqrt.approx.ftz.f32` can NEVER produce `0/0 = NaN` (`0` NaNs across all runs and `pcs_store`).
   - **Zero `ewald_store` Saturations:** Implement static `Q4.11` (`s = 8 = 2^3 > sqrt(32)`) AND compare with per-row `pow2_q115`; verify `0` out-of-range saturations across ALL stored entries (matching pow2 linear's `0` saturations).
   - **Live Inner-Recurrence `Q1.15` `R_stick` Differential:** Measure real trained inner-recurrence `Q1.15` half-even rounding vs truncation vs error-feedback/stochastic rounding on the converged Stage-1C weights (recording exact stuck-code fraction & bpb/recall delta!).
4. **`L4` 2D `(state_gain, dt)` Matched-Lyapunov Calibration:**
   - Replace the 1D `dt` sweep (which hit the `0.078` ceiling in Stage-1B, `0/9` matches) with a 2D `(state_gain, dt)` coarse-to-fine bisection bracket targeting `|lambda_L(L4) - lambda_L(L1)| <= 0.05` across seeds.

## 3. Two-Phase Execution & Verification
### Phase A — Unit Verification & Micro-Benchmark (`test_stage1c_kernels.py`)
1. Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) pure-CPU verification (`CUDA_VISIBLE_DEVICES=""`) of exact mathematical invariants, `Q4.11` saturation bound, `1e-30` zero-spinor guard, and 2D `(state_gain, dt)` calibration logic.
2. Run GPU verification via `host_resource_guard.py`:
   - Forward & backward parity of `pcs_wy_scan_triton` and `ewald_delta_triton` against exact PyTorch fp64/fp32 reference (`max_abs_err < 1e-4` fwd & bwd, finite-diff gradient check on small tensor, exact `det(M)=1` preservation, zero NaN on zero-input spinors).
   - Throughput + VRAM micro-benchmark at `BATCH=MICRO=32, T=256` comparing `L1` Triton vs Stage-1B baseline (`2,650.88 tok/s`). If `L1` is `<50K tok/s`, profile & optimize the Triton kernel BEFORE starting Phase B!

### Phase B — Full Converged 15-Run RTX 3080 Stage-1C Campaign (`run_stage1c_rtx3080.py`)
1. Run all 15 configurations (`L1, L2, L3, L4, L5` x 3 seeds `{101, 202, 303}`) inside a single guarded GPU invocation (`--timeout-seconds 1200`), targeting `>=450` updates per run (with per-run wall cap `60s` so total runtime stays `<=900s` and every single variant finishes cleanly!).
2. Record ALL Stage-1C metrics honestly (zero cherry-picking, zero loose thresholds):
   - `G1`: `1x -> 4x` (`T=256 -> T=1024`) bpb drift + absolute val bpb (3-seed mean ± std for every `L1..L5`).
   - `G2`: Contracting attractor Lyapunov exponent `lambda_L`, `L4` matched-`lambda_L` hit rate (`X/9` within `<=0.05`), kick recovery %.
   - `G3`: Linear `pow2_q115` saturations (`0` target), `ewald_store` `Q4.11` saturations (`0` target), W8A8/Q1.15 degradation, AND live inner-recurrence `Q1.15` `R_stick` differential (half-even vs trunc vs error-feedback).
   - `G4`: Hierarchical / T2 recall & OOD accuracy (3-seed mean ± std + permutation null check).
   - `G5`: Per-variant `tok/s`, total updates reached, peak VRAM (`MiB`), real NVML power/energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), `0` NaNs across all tensors/stores, and `0 B` PyTorch / `<50 MiB` NVML teardown.
   - `Track E`: `E1..E5` exact pass/fail table.
3. Save outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`:
   - `triton_crystalspinor_kernels.py`
   - `crystalspinor_model_v1c.py`
   - `test_stage1c_kernels.py`
   - `run_stage1c_rtx3080.py`
   - `STAGE1C_VERDICT.json`
   - `CRYSTALSPINOR_V0_STAGE1C_REPORT.md`
   - Updated `SHA256SUMS` (verify `sha256sum -c SHA256SUMS`)
4. Write a concise `<=35L` coordinator receipt at:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CRYSTALSPINOR_V0_STAGE1C_RECEIPT.md`
   containing: overall verdict (`PROMOTE` / `PARTIAL` / `FALSIFIED`), exact `L1..L5` table (updates, tok/s, `1x` bpb, `4x` drift, T2 recall, `lambda_L`, saturations, NaNs), `L4` bracket match count, `Q1.15` `R_stick` real-weight result, NVML energy/power & teardown proof, `3x -I` & parity counts, and `SHA256SUMS` count.
