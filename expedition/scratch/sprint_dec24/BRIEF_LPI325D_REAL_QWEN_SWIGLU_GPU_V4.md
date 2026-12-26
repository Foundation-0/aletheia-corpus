# Brief: LPI-325d — GPU V4 Real 196-Matrix Qwen2.5-1.5B W4A16_g128 + Fused Threshold-Sparse SwiGLU Hardware-MCP

Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/SOP27_WHY_PEEL_GPU_ASYNC_MCP_V3.md` and `PREREG_LPI325D_REAL_QWEN_SWIGLU_GPU_V4.md` first.

## Strict Constraints
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Wrap the single live RTX 3080 GPU pass in `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 420 -- ...` (verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` on exit; halt on any `0xc8` NVML fault bit).
- ZERO bare `assert`s anywhere (`if not ...: raise RuntimeError(...)`). ZERO threshold relaxation or cherry-picking — report honest `PASS` / `PARTIAL` / `FAIL` on every locked gate `KG-325d-1..4`!

## Part A: Real 196-Matrix Qwen2.5-1.5B Held-Out Quality + Temperature-Scaled (`T*`) Anti-Null Audit (`KG-325d-1`)
- Model: offline cached `Qwen/Qwen2.5-1.5B` (`8faed761d45a263340a0528343f099c05c9a4323`), all 28 layers (`196` projections: `Q,K,V,O` + `gate,up,down`).
- Dataset: offline cached `Salesforce/wikitext` `wikitext-2-raw-v1`, strictly disjoint `train` (calibration if needed) vs `1024`-token `test` targets (same 4 x 256-token evaluation split as V3 for exact apples-to-apples comparability!).
- **Quantized Bulk (`W4A16_g128`):** Group-128 symmetric INT4 (`4.125 bpw`, exact pack/unpack round-trip check across all 196 matrices; optionally compare plain RTN vs Hadamard-rotated or AWQ-scaled `W4A16_g128` on train-only calibration, picking ONE fixed scheme cleanly before test eval!).
- **Fused Threshold-Sparse SwiGLU `down_proj` Router (`8960 = 70 x 128`, 0 dead pad):**
  - Score neurons directly on `h = silu(gate(x)) * up(x)` using `s_j = |h_j| * col_norm_j` (where `col_norm_j = ||W_{down,:,j}||_2` is precomputed once from weights — ZERO input permutation, ZERO full `argsort`!).
  - Evaluate:
    1. `Dense FP16` gold reference PPL
    2. `W4A16_g128 Full` (`100%` SwiGLU) PPL & KL-to-Dense
    3. `W4A16_g128 + Active SwiGLU Normal (35%)` vs **`100` matched-budget `Shuffled Null (35%)` draws** (exact `p`-value, Holm-corrected, **PLUS optimal 1-parameter temperature-scaled `T*` PPL for both Active and Null** so temperature/logit-norm confounding is impossible!)
    4. `W4A16_g128 + Active SwiGLU Cool (25%)` vs **`100` matched-budget `Shuffled Null (25%)` draws** (raw + `T*`!)
    5. Clean SwiGLU Pareto sweep across `p_act in {0.15, 0.20, 0.25, 0.35, 0.50, 0.70, 1.00}` (Active vs matched Null).
- **Companion True-Ternary (`1.58-bit` / `W2_g128` + Hadamard/Cholesky-GPTQ) Arm:**
  - Run a clean calibration/eval arm testing whether group-128 Hadamard + diagonal/Cholesky GPTQ 1.58-bit ternary (on `Qwen2.5-1.5B`, train-only calibration!) holds healthy PPL on pretrained dense weights (comparing Full, Active 35%, and Shuffled Null 35%) — if RTN/GPTQ ternary still collapses on pretrained dense weights without QAT, report exact PPL/KL numbers honestly as the PTQ-vs-QAT ternary boundary!

## Part B: Real 196-Matrix Qwen2.5-1.5B CUDA-Graph Triton Benchmark & Single-Cycle `SEIG-5` (`KG-325d-2`, `KG-325d-3`)
Build `kernels_v4.py`, `bench_v4.py`, `qwen_v4.py`, `audit_v4.py`, `verify_v4.sh` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/`:
- **Fast W4A16_g128 Triton Kernels (ALL 196 real Qwen projections — NO 112-tiny-matrix router waste!):**
  - Dense `W4A16_g128` fused Triton kernel for `Q, K, V, O, gate, up` (plus dense `W4A16_g128` `down_proj` baseline): fuse `Q+K+V` (`1536 -> 2048`) and `gate+up` (`1536 -> 17920`) per layer where algebraically identical (exact equivalence verified vs unfused!) to crush launch overhead, using fast `B=1` split-K GEMV and `B=8, 32` native FP16 `tl.dot` Tensor Core GEMM!
  - **Active Sparse `W4A16_g128` `down_proj` kernel (`8960 -> 1536`):**
    - Lightweight threshold/topk mask fused with SwiGLU (`h = silu(gate) * up`) -> sparse active-neuron index list (no channel permutation!).
    - At `B=1`: sparse `W4A16` GEMV skipping `65%` (normal `35%`) or `75%` (cool `25%`) of input columns (`>= 1.5x` faster than dense `W4A16` `down_proj`!).
    - At `B=8, 32`: union-active / block-compacted or token-grouped sparse `W4A16` `tl.dot` GEMM (do NOT fall back to 32x weight-reread SIMT GEMV! Measure real active-union sparsity on real Qwen test batches `B=8, 32` honestly!).
- **Single-Cycle Schmitt `SEIG-5` (`0.98 / 0.92`) Stress-Recovery Test:**
  - Warm GPU `>= 2 s`, run step-interleaved paired A/B replays (`Active` vs `Shuffled Null` at equal budget inside the same 50 ms epoch) across `B in {1, 8, 32}` for **Dense FP16 cuBLAS**, **Dense W4A16_g128 Full**, **W4A16_g128 + Active SwiGLU (35%)**, **W4A16_g128 + Cool SwiGLU (25%)**, **Adaptive SEIG-5**, and **Shuffled Null**.
  - Run ONE clean isolated stress-recovery cycle (`1` controlled GPU load ramp -> cool recovery) verifying `<= 2` Schmitt transitions, `0` 1-tick chatter, `>= 15%` `down_proj` wall drop on `35% -> 25%`, and `<= 0.1%` telemetry read tax.
- **Fair Numerical Check:** Local Triton rel-L2 `< 5e-4` vs FP32, and 28-layer chain rel-L2 `< Dense FP16` chain (`<= 1.25 * sqrt(L) * rms_loc`), plus live GPU Paired-RoPE Hermitian XOR (`160/160`).

## Part C: Isolated 3-Mode CPU Replay & Planted Faults (`KG-325d-4`)
- `verify_v4.sh` running `audit_v4.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) using saved `replay_v4.json`, catching `>= 16` planted faults (including `T*` inversion detector, single-cycle Schmitt chatter, shuffled-null swap, calibration/test leakage, `W4A16` pack/unpack corruption, fused QKV/gate-up parity, NVML `0xc8` guard) with bit-identical stdout.

## Deliverables
1. Code + `replay_v4.json` + `verify_v4.sh` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/`
2. Detailed honest report `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_async_hardware_mcp/GPU_ASYNC_HARDWARE_MCP_V4_REAL_QWEN_REPORT.md`
3. Compact receipt (`<= 35` lines) `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SUMMARY_LPI325D_GPU_V4.md`.
