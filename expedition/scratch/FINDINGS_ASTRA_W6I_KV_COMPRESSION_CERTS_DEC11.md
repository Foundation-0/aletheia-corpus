# KV compression certificates

- Public repository [Moissanite-Labs/kv-compression-certs](https://github.com/Moissanite-Labs/kv-compression-certs) · Apache-2.0
- Clean local and remote main at `2c9bf344a5fed6189155b86706c8ff9fbaf99f08`.
- 27 records cover 4 MLA, 2 RoPE, 6 spectrum, 4 quantization, 2 drift and 9 packed cases.
- 25 regression tests and 12,723 native checks passed (6,361 dispatched, 6,362 portable).
- Python and C each killed 1,277/1,277 numeric mutations. The record verifier rejected 918/918 corruptions.
- 66 content scores and 6 fused outputs agree exactly across 18 heads. Rank one retains 1/32 of the cache.
- Coupled RoPE gave −8/5 versus −4/5 after a naive swap. 11 gaps were nonzero. All 16 decoupled scores matched.
- Tall rank-one truncation lost 10/35 squared energy and retained 5/7. Sharp and strict logit bounds passed.
- Centering reduced per-token squared error by 4,096 for unchanged codes and zero cross term. Ties raised it by 1/2.
- Outlier relative error was 2,048 for calibrated INT4 and 522,240 for bf16. Centered error was zero for both.
- Binary32 and bf16 absorption each dropped score rank from 2 to 1. Maximum score drift was 2.
- 45 INT2/4/8 batches, 211,203 tokens, lengths 128–16,384. Scalar, AVX2, AVX-512F and automatic dispatch differed from Python by 0 bits.
- INT4 at length 16,384 and rank 128 reached 61.13 Mtokens/s and 3.91 GB/s on AVX2, 4.53× scalar C and 896.82× Python.
- Peak RSS was 34,552 KiB for the benchmark and 133,820 KiB for a clean check including compilation. Single thread, WEIGHTS=0.
- Clean checkout, portable build and sanitizer checks passed. SHA256SUMS covers all 25 other tracked files.
- audit-check PASS. All 10 Python files had identical output across three strict modes. No leaks, bytecode caches or bare assertions.
