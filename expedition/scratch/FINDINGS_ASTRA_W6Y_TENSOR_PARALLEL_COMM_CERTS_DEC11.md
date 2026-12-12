# Tensor-parallel communication certificates

[Public repository](https://github.com/Moissanite-Labs/tensor-parallel-comm-certs) · Apache-2.0 · main
Commit `101187f4d79a8447c662d9ba1ed006522a3c4a76` matches the clean local checkout and public clone.

- All 71 records replayed byte for byte. All 35 unit tests passed in each of three isolated modes.
- 13 exact projection layouts at P = 1, 2, 3, 4, 8 had zero residual. Tests covered 1,920 more ordered partitions.
- 10 ring and Rabenseifner cases matched direct sums and mean sent volume 2(P−1)/P.
- Five sequence layouts matched dense rational base-2 attention on every query.
- Four witnesses exposed repeated bias, stale shards, a truncated ring and a forged traffic bound.
- Binary32 and bf16 flipped top-1 in 14 of 24 cases. At P = 8, flat/tree/ring scored −2/2/1 against 1/2.
- Ten reproducibility records covered 968,472 integer reductions on two grids with zero differing bits.
- Five fixed-point cases covered 44 layouts. Scalar, AVX2, AVX-512F and auto matched Python across 528 projections and 1,936,944 reduction lanes.
- C11 self-tests passed 120 projections and 360 reductions, also under address and undefined-behavior sanitizers.
- Killed 148/148 source mutants. Rejected 710/710 record edits, 8/8 stream attacks and 1,152/1,152 native bit flips.
- Single-process projection speedups vs scalar were 3.46×/5.73× for ring and 3.32×/5.96× for tree (AVX2/AVX-512F).
- Standalone reduction speedups were 1.26×/1.11× for ring and 1.12×/1.12× for tree. No network timing.
- Clean make check peak RSS was 143,204 KiB per process and 150,856 KiB for the sampled process tree. OMP_NUM_THREADS=1, WEIGHTS=0.
- audit-check PASS across 21 files. All 12 Python files passed all three modes. Zero leaks, bytecode caches or bare assertions.
- SHA256SUMS verified all 20 other tracked files. A fresh public clone passed make check.
