# Moissanite-Labs/attention-exact-certs
Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5k-attention-exact-certs` on main, clean, no remotes or pushes.
Commit `8681d69a5c30eb45069835cbdf2fbcc4f9d5fdcc`
SHA256SUMS SHA-256 `731dcb1e2b95e6dcc34ee278a4b61d5c0f64cfb459da1e84ac57972159418c62` verified 35/35 files.
Apache-2.0 © 2026 Moissanite-Labs Contributors · WEIGHTS=0
68 certificates (A 13, T 13, X 3, R 10, E 23, K 6), plus 6 cross-language boundary records.
4 Python modes (-I -B with/without -O and -W error) and C11 -O3 and ASan/UBSan (auto and forced scalar) matched byte for byte.
Verification SHA-256 `8b0a82d6656566e093683556efeda24eb375b8ef4d8977d664bcae7b80de5825`
0 rational residual at B=1,2,3,4,7,8,16,32,N and two irregular schedules, both folds. Shift and causal leakage residuals 0.
Exact exponential gap identities, S7/S8 intervals and positive dyadic bounds through ±10,000 logits. Binary64 can lose shifted tails.
RoPE SO(2), Chebyshev, relative dot through 8,192, bias linearity and error norm, GQA and orthogonal gauge verified.
Sharp eviction witness attains radius and ε·diameter bounds (∞ error 8/11, squared ℓ2 100/121). ε/(1−ε)·diameter has slack.
Zero sink scales output by 1−p₀. Removing p₀=19/20 gives 19× original output as error. A denominator floor cannot guarantee rank recovery.
N=256, d=64 changed lanes (16/64, 16/256, 64/256) bf16 47/60/59, binary16 55/55/56, binary32 13/8/17.
Q16 scalar and AVX-512F 0-bit difference across 6 shapes × 5 tiles (16,32,64,128,256), 30 cases per backend.
i9-11900H median AVX-512F speedup 3.49× vs -O3 scalar C and 1315.68× vs Python on 24 row cases, 5 sweeps after warmup.
One CPU, OMP_NUM_THREADS=1, CUDA_VISIBLE_DEVICES="", supplied base-two scores. Timings and logical GB/s in bench/results.md.
510 directed partitions, 20 Python API, 11 C arithmetic/hash, 300 valid + 17 invalid kernel boundary cases per C build.
78/78 mutants killed (52 malformed records + 1 duplicate stream + 12 Python + 13 C source), 0 sanitizer diagnostics.
Peak per-process RSS 33,352 KiB verification, 37,964 KiB benchmark, 141,104 KiB including clean build and audit (<250 MiB).
Law-4 novelty tag N0 mathematics, N1 engineering candidate for exact tiling-invariant fixed-point certification and AVX-512F kernel.
