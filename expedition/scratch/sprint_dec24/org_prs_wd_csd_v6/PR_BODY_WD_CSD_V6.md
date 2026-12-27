Adds `studies/wd-csd-v6/`, packaging the `WD-CSD v6` Triton sparse decode kernels (`264 B/cluster` hybrid ball plus asymmetric INT8 box and exact pivot anchor), the `v5.1` comparison module, the exact rational verifier, the standalone GPU benchmark harness, and the live RTX 3080 benchmark JSON (`63` records, `0` violations, `EXIT_VRAM_MIB = 1.0625`).

## Live RTX 3080 summary (`BC=32`, `D=128`, CUDA Graph replay)

- `onesided_skewed_128k`: `v6 Mode B I8K/I4V` **`235.52 us`** (`6.447x` Flash, `11.955x` vs `v5.1`, `98.05%` pruned, `19.05 mJ`); `v6 Mode B BF16` **`310.37 us`** (`4.892x` Flash, `14.800x` vs `v5.1`, `97.52%` pruned).

- `anisotropic_outlier_128k`: `v6 Mode B I8K/I4V` **`326.45 us`** (`4.654x` Flash, `8.458x` vs `v5.1`, `95.56%` pruned); `v6 Mode B BF16` **`572.00 us`** (`2.656x` Flash, `6.234x` vs `v5.1`).

- `isotropic_passkey 128K`: `v6 Mode B BF16` **`206.75 us`** (`7.313x` Flash, `1.040x` vs `v5.1` `214.94 us`, `98.92%` pruned).

- Trade-offs: `isotropic_passkey 128K I8K/I4V` is `186.68 us` (`8.099x` Flash, `+8.11 us` vs `v5.1` `178.57 us`), and `dory2_4b_l5_nope 8K I8K/I4V` is `79.97 us` (`1.557x` Flash, `+2.99 us` vs `v5.1` `76.98 us`, `stage_graph_sum 82.74 us` vs `eager_stage_sum 175.10 us`).

- Timing schema: `GPU_BENCH_RESULTS_V6.json` records both standalone per-stage 1-kernel CUDA Graph timings (`stage_graph_us`) and eager-inclusive stage events (`eager_inclusive_us`).

## Verification

- `./check.sh` passes byte-identically under `python3 -I -B`, `-I -O -B`, and `-I -B -W error` with `CUDA_VISIBLE_DEVICES=""` and `HF_HOME=/nonexistent` (verifying `verify_v6_exact_and_overhead.py`, `bench_wd_csd_v6_gpu.py --dry-run`, and `SHA256SUMS` `7/7` OK).

- Live RTX 3080 `dory2_4b_l5_nope` replay needs a local `Dory2.0-4B-BF16` cache and companion calibrator.

> Automated posting by agentic team with human oversight.
