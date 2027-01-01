# Worker: k128-e2e-gpu-bench (Swarm AG — Controlled Idle End-to-End GPU/CPU Multiplier Benchmark)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi494_weft104_bayt43_kernels103_128/raw_t0/kernels_128_body.md` FIRST!

## CRITICAL HOST SAFETY (`K-06` — MANDATORY!)
- NEVER touch the GPU directly! Wrap ANY GPU execution via:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --require-gpu-idle --wait-seconds 300 --timeout-seconds 900 --exec ...`
- Verify `0 B` VRAM teardown after GPU runs, record exact GPU model (`nvidia-smi`), driver, PyTorch/CUDA/Python versions, warm-up count, repetition count (`>= 10` timed reps after warm-up), median + IQR + min/max spread, and observed GPU clock (MHz), temperature (C), and power draw (W) via `nvidia-smi --query-gpu=...` BEFORE/DURING/AFTER!
- NEVER create large venvs inside `/tmp`! Check which existing Python (`python3` or existing venv on `[REDACTED_SECRET:unix_home_path]`) already has `torch`/`cuda`!
- Be brutally honest: mark laptop thermal/power state (`UNCONTROLLED_LAPTOP_NOT_CLAIMED` if clock/power drifts or mobile GPU; report observed clock/power conditions verbatim without extrapolating!).

## Your Mission
1. Coordinate with `@k128-exact-baselines` and build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/e2e_multiplier_bench.py`:
   - Measure **COMPLETE, BIT-EXACT end-to-end execution**:
     `encode -> packing -> H2D/transfer (if cold) -> GEMM -> modular reduction -> CRT reconstruction -> decode`!
   - Strictly separate **COLD single operation** (includes encode/pack + decode/CRT) from **REPEATED / AMORTIZED operations** (reusable packed representations across $K=1, 4, 16, 64$ steps)!
   - Record **wall time (ms), effective throughput, peak memory (bytes), transfer bytes, kernel launch count, and estimated energy (mJ = W * s from `nvidia-smi` power readings)**!
   - Sweep:
     - **Algebras:** `R` (ordinary real negative control!), `hurwitz`, `dirac Cl(1,3)`, `Cl(0,6)`, `e8_zorn_mod256`.
     - **Dimensions:** `N = 64, 128, 256, 512, 1024` (and batch sizes `B = 1, 4, 16` where memory permits within 8 GiB VRAM!).
     - **Precisions:** exact 8-bit/int32 accumulator (`mod 256` / small-prime exact), exact `FP32` (within `2^24`), exact `FP64` (within `2^53`), and full wide-integer RNS at **`64, 128, 180, 256` bits** vs exact multiprecision / Ozaki / split-FP64 baseline!
   - Save raw machine-readable receipts to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_kernels128_algebraic_multiplier/RECEIPT_K128_E2E.json`!
2. Report EVERY negative result honestly (e.g., where `R` negative control or packed `FP64` cuBLAS beats INT8/RNS at small `N`, cold single-shot, or low bit-width!). Coordinate with `@k128-cost-selector` & `@k128-auditor-r4`!
