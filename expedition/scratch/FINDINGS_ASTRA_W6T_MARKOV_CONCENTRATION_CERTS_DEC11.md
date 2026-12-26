# Markov concentration certificates

- Published [Foundation-0/markov-concentration-certs](https://github.com/Foundation-0/markov-concentration-certs) on public main under MIT 2026.
- Commit `e8af8c02f99b75f6d39060d32978ad00e1f42bc2` matches the remote tree. Local checkout clean.
- 28 canonical records cover 6 graphs, 4 chain obstructions, 15 probability cases and 3 binary64 contrasts.
- 60/60 tests passed per isolated mode, 180/180 across the three modes, zero skips. All 15 Python files had identical stdout across modes.
- 128/128 source mutations killed and 672/672 distinct corrupt records rejected. Scalar-only build also passed 60/60 tests.
- Six exact minimum cuts and Cheeger certificates. Three rational gaps and three quadratic roots isolated within 2^-24. Barbell Φ = 1/13, Paley Φ = 4/9.
- All 204 unordered pairs satisfy the commute identity with zero residual. Barbell 26 + 26 = 2 × 13 × 2 = 52.
- Fair ruin gives k/N and k(N−k). With N = 8, p = 3/5, k = 4, win = 81/97 and mean time = 1300/97.
- Stopped doubling has finite-horizon mean 0 and almost-sure limit 1.
- Six LLL cases cover symmetric and asymmetric SAT and coloring plus two failures. Asymmetric thresholds 64/375 and 2/15 exceed 1/8.
- Cantelli attains 1/3 at t = 2. Forging variance 1 gives the rejected bound 1/5. Azuma tail 1/16 and independent sum tail 53/576.
- Binary64 mass drift ≈ −1.8964e−14 after 4,096 steps at bridge 1e−10. At 1e−18 the Rayleigh bound flips sign. Biased ruin loses a positive tail to underflow.
- Scalar, AVX2, AVX-512F and Python agreed bit for bit. Q60 steps are exact. Optional Q30 projection preserves mass.
- One 256-state benchmark measured scalar C 206.66× vs Python, AVX-512F 851.06× vs Python and 4.12× vs scalar. Packed buffers, CPU time, seven batches.
- Single thread. Benchmark peak RSS 24,604 KiB. Peak across three make check runs 27,672 KiB.
- audit-check PASS, safety scan PASS, WEIGHTS=0, zero caches, leaks and bare assertions. SHA256SUMS verifies all 24 other tracked files.
