# SQ4_E8Y CUDA upgrade · 12 December 2026
[PR #151](https://github.com/Moissanite-Labs/siliquant/pull/151) · `feat/sq4-e8y-fused-linear` · `a932382d3e77381f543d88db6f80d6d8c3da34d6`
Decode B=1–8 uses four rows per warp, 128-bit reads per subscale, exact mantissa extraction and up to eight disjoint FP32 split-K sums.
Prefill B≥9 uses pipelined BF16 or range-scaled FP16 `tl.dot` tiles. FP32 inputs retain IEEE tile sums. The 144-byte layout and C11 source are unchanged.
CUDA events time interleaved projections after warmup with one wait per set. The harness reports median, p90, effective GB/s and TFLOP/s.
For |ref|≤1 the FP32 error must stay below 1e−5. Above one the limit is 1e−5 + 2ε₃₂|ref|, checked element by element.

## RTX 3080 Laptop
| Revision / baseline | Median ms | GB/s |
|---|---|---|
| bf8d826 · old kernels, new timer | unavailable | unavailable |
| a932382 · split-K and Tensor Cores | unavailable | unavailable |
| cuBLAS BF16 and Python unpack | unavailable | unavailable |
Both runs stopped at CUDA initialisation. Xid 119/154 preceded the run, the driver requires a reset and the desktop holds the device. No reset performed.
GPU parity, HBM saturation and speed relative to cuBLAS remain unmeasured. Use the synthetic CUDA command in docs/sq4_e8y.md at both revisions.

## Verification
Triton 3.9 compiled 114 cases plus 30 single-split prefill cases for SM80/86/89/90. cuobjdump reported zero stack and local bytes.
SM90 PTX/SASS showed predicated ld.global.v4.b32 / LDG.E.128, cp.async and wgmma.mma_async / HGMMA. SM8x emitted mma.sync / HMMA.
SM90 registers per thread at long K were 40–107 decode, 92–133 BF16 prefill and 96–128 FP16 prefill.
The interpreter matched every coordinate of the identity tile exactly. FP32 at M=19, K=2304 reached max abs 5.96e−7, max rel 6.88e−5.
At M=13, K=4096/10240/12288, B=1/4/8/16/32/128, interpreter FP32 max abs was 1.79e−6, max rel 8.40e−4 and relative L∞ 6.29e−7.
AVX2 and AVX-512F passed all 30 synthetic cases each. Max abs was 2.62e−6 and 2.50e−6 respectively, relative L∞ ≤6.70e−7.
Elementwise max rel was 2.03 and 1.67 respectively at a nearly cancelled reference of 2.46e−7. Both absolute errors there were below 5e−7.
WEIGHTS=0. C11, ASan/UBSan, isolated three-mode CPU checks and standalone bundle passed. Pytest in two runs gave 701 passed, 3 skipped (CUDA ×2, external weights ×1).
All 11 GitHub checks passed at the pushed SHA. Local compilation and parity logs are in `build/sq4-e8y-sm90/`.
