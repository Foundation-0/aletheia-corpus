# WD-CSD decode receipt · 2026-12-26
H4=0 · CPU only · CUDA_VISIBLE_DEVICES="" · Triton 3.9.0 interpreter and offline sm_86.
[Engine](fused_wd_csd_decode.py) · [proof and roofline](DESIGN_AND_BOUNDS.md) · [full results](R4.stdout).
R4 passed with identical stdout, empty stderr and no bare assertions in all six Python files.
R4.stdout SHA-256 `a5694e75f5eb0744c3456d18b0b906aa21dd075eeffbe9cead089d6d05f7ba7d`.
200 mixed cases per margin, 951,543 valid scores each, zero interval, list or mass violations.
The interpreter load trace saw only the retained tail token and no KV reads on a fully masked tile.
Margin 15 reached max FP64 pruning and FP32 decode errors of 4.797e−7 and 4.797e−7.
Margin 20 reached max FP64 pruning and FP32 decode errors of 3.211e−9 and 1.204e−7.
200 additional L1-normalized BF16 queries matched dense BF16 exactly at both margins.
Fixed margins cannot ensure universal output parity. A mixed stress cast differed by 2.4414e−4.
Use `margin_for_mass` with a value-norm bound for exact-arithmetic pruning error.
Real cached Dory BF16 L5 24/8 on direct embeddings retained 768/768 clusters. Output projection error was zero.
Synthetic correlated 128-D passkeys retained 8/8 needles and pruned 455/512 clusters (88.87%).
All 89 offline variants passed with zero spill stores or loads, peak 172 registers/thread and 2048 shared bytes.
At 8K, 32/8, D128, Bc32, split 8, register/shared-byte pairs were 48/512 screen, 64/1024 BF16, 96/512 INT8, 24/2048 reduce.
[Guarded GPU benchmark](bench_wd_csd_decode_gpu.py) staged only. No latency, energy or exit VRAM measurement.
SHA256SUMS includes the brief and live transcript. Only the transcript hash is refreshed until its writer closes.
