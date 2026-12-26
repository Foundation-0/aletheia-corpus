# Nanbeige4.3-3B RTX 3080 Fused Triton W4A16 GEMV/GEMM Upgrade (Wave-2 Local Baseline)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep` (cwd `[REDACTED_SECRET:unix_home_path]/Projects/expedition`).
Your mission: replace the naive Python/PyTorch nibble-unpack W4A16 linear forward (`1.92 tok/s` decode, `5.552 GiB` NVML peak) with a verified **fused Triton W4A16 GEMV/GEMM kernel** so `Nanbeige/Nanbeige4.3-3B` (DualLoop, 22 shared layers x 2 passes = 44 logical KV slots, 8K context) achieves interactive RTX 3080 speed (`>=25-60 tok/s` decode target), cuts peak NVML VRAM below `5.50 GiB` (turning `6/6` gates to `PASS`), preserves exact 8K passkey recall (`"729184"` + EOS), and reports both decode-only and full-run NVML energy metrics (`$0` cloud spend).

## 0. Mandatory First Reads
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_RTX3080_RECEIPT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/NANBEIGE43_RTX3080_VERDICT.json`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/nanbeige43_compat_shim.py`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/run_nanbeige43_rtx3080.py`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep/test_nanbeige43_shim_cpu.py`

## 1. Environment & Non-Negotiable Rules
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (Triton 3.9.0, PyTorch 2.15.0+cu132, RTX 3080 8 GiB VRAM).
- **ALL GPU commands MUST be wrapped with:**
  `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 HF_HUB_DISABLE_PROGRESS_BARS=1 TRITON_DEFAULT_FP_FUSION=1 CUDA_VISIBLE_DEVICES=0 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --max-gpu-mib 50 --timeout-seconds <N> -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B <script>`
- All 8 pinned `Nanbeige/Nanbeige4.3-3B` files are ALREADY staged & verified in `$HOME/.cache/huggingface/hub/models--Nanbeige--Nanbeige4.3-3B/snapshots/1839e48bbb22c1991b1b7ff53122a26d981fc82d` (`HF_HUB_OFFLINE=1`, zero downloads needed!).
- **WEIGHTS=0 in `expedition/`**: NEVER write any model weights/checkpoints inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **0 bare `assert`s** (explicit `RuntimeError` checks for `-I -O -B` parity).
- **Strict GPU teardown:** `torch.cuda.memory_allocated() == 0`, `torch.cuda.memory_reserved() == 0`, NVML `<50 MiB` above baseline.
- **ZERO Lean builds**, **ZERO git pushes/PRs**, **ZERO cloud spend**.

## 2. Engineering Deliverables
1. **`triton_w4a16_gemv.py`**:
   - Fused Triton W4A16 kernel supporting the exact packed weight layout (`uint8` packed int4 + group-128 `fp16` scales) already used in `nanbeige43_compat_shim.py` (or a clean coalesced layout optimized for `K`-contiguous / `N`-contiguous RTX 3080 bandwidth — pack once at layer load time!):
     - **Decode path (`M == 1` or small `M <= 8`):** Split-K or vectorized warp-coalesced Triton W4A16 GEMV reading packed `uint8` / `uint32` weights + group scales directly from global VRAM into registers, dequantizing in-register to fp16/fp32, accumulating in fp32, and writing fp16 output — **ZERO transient dense FP16 weight tensor allocation!**
     - **Prefill path (`M > 8`):** Tiled Triton W4A16 GEMM (or fused small-tile dequant + `tl.dot`) with **ZERO full-matrix dense FP16 materialization** so peak VRAM stays minimal!
   - Also check whether quantizing `lm_head` (or keeping `lm_head` in W4A16 vs FP16, or offloading `embed_tokens` cleanly) saves peak VRAM without hurting exact 8K passkey `"729184"` recall — keep `embed_tokens`/`lm_head` quality intact and document exact VRAM breakdown!
2. **Kernel Parity & Speed Verification (`test_triton_w4a16_gemv.py`):**
   - Pure CPU `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) checks on packing/unpacking & metadata.
   - Guarded GPU parity checks against exact PyTorch dequant + `F.linear` reference across all real `Nanbeige4.3-3B` linear shapes (`q_proj`, `k_proj`, `v_proj`, `o_proj`, `gate_proj`, `up_proj`, `down_proj`, `M in {1, 4, 16, 128, 512}`): verify `max_abs_err < 5e-3` (and fp32 accum relative error `< 1e-3`) + microbenchmark achieved GB/s & speedup over naive PyTorch unpack!
   - If `M=1` single-projection bandwidth is `<140 GB/s` on RTX 3080, tune `BLOCK_N` / `BLOCK_K` / `SPLIT_K` / `num_warps` / coalesced `(N, K//2)` vs `(K//2, N)` layout BEFORE running the full model benchmark!
3. **Full End-to-End `Nanbeige/Nanbeige4.3-3B` 8K RTX 3080 Benchmark (`run_nanbeige43_rtx3080.py` updated cleanly):**
   - Run full 8,160-token prefill + 64-token (or 32-token + 128-token steady-state decode timing) on RTX 3080 via `host_resource_guard.py`.
   - Record BOTH:
     - Steady-state decode speed (`decode_tok_s`) & decode-only NVML power/energy (`decode_nvml_avg_power_w`, `decode_energy_j_per_tok`, `decode_energy_tok_per_j`), AND
     - Full-run prefill + decode metrics (`prefill_tok_s`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
   - Record exact before-vs-after comparison (`naive PyTorch 1.92 tok/s / 5.552 GiB NVML` vs `fused Triton W4A16`), `8K` passkey recall (`"729184"` + EOS), Pass-1 vs Pass-2 drift & `Q1.15` `R_stick` probe, and verify ALL 6/6 gates (`torch_peak_le_5_5_gib`, `nvml_peak_le_5_5_gib`, `host_rss_lt_12_gib`, `torch_teardown_zero`, `nvml_teardown_lt_50_mib`, `passkey_and_coherence`).
   - Update `NANBEIGE43_RTX3080_VERDICT.json`, `NANBEIGE43_RTX3080_RECEIPT.md`, and write a concise `<=30L` summary receipt at:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANBEIGE43_TRITON_RTX3080_RECEIPT.md`
     plus `SHA256SUMS` inside `wave2_prep/` (verified `sha256sum -c`).
