### 3-Pass Cold / Warm / Thermally-Soaked Laptop-8GB Telemetry

| Pass | `majflt_delta` | `minflt_delta` | RSS (MiB) | Peak VRAM (MiB) | SM MHz | Mem MHz | Power (W) | Temp (C) | `throttle_mask` | TTFT (ms) | Decode (tok/s) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|---:|
| `PASS1_COLD_FILE_BACKED` | 2 | 751 | 624.98 | 601.19 | 1245.0 | 6001.0 | 20.56 | 56 | `0x0` | 67.691 | 271.59 |
| `PASS2_WARM_CACHE_COOL_GPU` | 0 | 1 | 625.17 | 601.19 | 1245.0 | 6001.0 | 20.56 | 56 | `0x0` | 24.760 | 271.88 |
| `PASS3_THERMALLY_SOAKED_GPU` | 0 | 1 | 625.23 | 601.19 | 1512.0 | 6001.0 | 78.47 | 68 | `0x404` | 23.330 | 366.98 |

- **Classified Bottleneck Regime:** `FILE_BACKED_WARMUP` (cold/warm TTFT ratio `2.7339x`, warm->soaked SM drop `-21.45%`, tok/s delta `-34.98%`).

### Kernel Parity & Speedup (Real `Qwen4-35B-A3B` Tensor Dimensions)

| Kernel | Qwen4 Shape | Pure-Py (ms) | C11 AVX2 (ms) | CUDA `sm_86` (ms) | C11 vs Py | CUDA vs Py | Max Abs Err |
|---|---|---:|---:|---:|---:|---:|---:|
| `d4_shift256_h64_gemv` | `[512, 2048]` | 48.001 | 0.0193 | 0.0102 | 2480.1x | 4687.6x | `4.76e-06` |
| `e8_h64_gemv` | `[2048, 2048]` | 100.276 | 0.5109 | 0.0205 | 196.3x | 4896.5x | `1.41e-05` |
| `e8_ple_gl128_gemv` | `[512, 2048]` | 103.812 | 0.5467 | 0.0242 | 189.9x | 4283.6x | `2.70e-05` |
| `packed_q5_kv_sparse_attn` | `{'T': 512, 'n_q_heads': 16, 'n_kv_heads': 2, 'hd': 256, 'idx_hd': 128, 'top_k_blocks': 16}` | 76.799 | 3.9311 | 0.0738 | 19.5x | 1040.2x | `3.67e-08` |
| `tiled_lm_head_8192` | `[248320, 2048]` | 186245.1* | 6.863 | 3.500 | 27135.8x | 53215.5x | `6.62e-06` |
