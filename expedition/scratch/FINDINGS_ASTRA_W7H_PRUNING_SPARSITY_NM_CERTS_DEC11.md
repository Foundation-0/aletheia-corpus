# Structured pruning certificates

[Moissanite-Labs/pruning-sparsity-nm-certs](https://github.com/Moissanite-Labs/pruning-sparsity-nm-certs) is public on main under Apache-2.0.
Commit `8b2a8af11bb1ee1b611102e545bf56c6cb6e5142` matches the clean local checkout.
Fresh public clone passed `make -j1 check`, including ASan, UBSan and portable scalar.
193 records cover 96 OBS solutions, 80 masks, 12 illegal pairs, 2 policies, 1 ridge and 2 drift cases.
40 unit tests passed in each of three isolated modes. All 13 Python files passed direct parity.
160/160 source mutants killed and 2,140/2,140 distinct corruptions rejected.
OBS/SparseGPT fixed-support refits passed exact positive pivots, KKT and independent C checks.
With d = new − old, H_FF d_F = H_FS w_S. There were 92 strict gains and 4 ties.
The singleton example improved from 1/18 to 32/765. Ridge 1/2 restored pivots (3/2, 3/2, 7/6).
All 4,116 metadata fields checked. Six legal 2:4 codes round-trip with zero error.
2:4 halves value count. Byte-aligned int8 storage including metadata saves 37.5%.
Outlier magnitude loss was 5004 versus Wanda 17/2 and Wanda plus OBS 13/2.
Both greedy rules cost 109/10 versus joint 8, an excess of 29/10.
Binary32 and bf16 drift gave 89/32 versus naive 5/2 and exact 2, with nonzero KKT residuals.
516 native matrices, 2,064 path comparisons, 512 metadata byte tests and 304 Python oracle matrices passed with zero differing bits.
AVX-512F 128×1024×64 GEMM reached 16.42/15.40 GMAC/s and 6.55×/6.12× dense for int8/int16.
AVX2 int16 GEMV ran at 0.91× dense. Timings are local medians of five batches.
Peak child RSS was 151,644 KiB for a clean single-thread check. OMP_NUM_THREADS=1.
audit-check PASS on 25 files. WEIGHTS=0. Zero leaks, caches or bare assertions.
SHA256SUMS verified all 24 other tracked files.
