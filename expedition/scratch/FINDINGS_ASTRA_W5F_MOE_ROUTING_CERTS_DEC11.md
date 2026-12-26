# Sparse MoE routing certificates

- Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5f-moe-routing-certs` on clean `main` for `Moissanite-Labs/moe-routing-certs`.
- Commit `fc435ca093ff96a5d297ee6f9a84ac9a99d0ecc1`.
- SHA256SUMS digest `1c577a8e446d3ac7c81c4e229ad6352ffbc8280931501bedfa2c4c49e6ed0b9a`. All 38 entries verified, including a clean export.
- CPU only, single thread, WEIGHTS=0. No network calls, pushes, PRs or Lean builds.
- T=16, E=8, k=1, C=2. Loads (10,2,2,2,0,0,0,0). U={0,…,9} reaches only expert 0. Fixed flow 8 and tight deficit 8. Complete flow 16.
- Eight tokens drop (50%). For k>1 the excess-load formula counts rejected assignments. Entropy deficit (5/8) log₂ 5 bits.
- Auxiliary loss 159/200 with anti-correlated marginals, 7/2 with both equal to f, 1 at uniformity. Separate softmax loss < 709/920.
- Bias (−3/200,0,…,0) gives strict winners, two per expert. Primal = dual = 3488/25, gap 0, drops 0. All 16 E,k shapes checked exactly.
- Expert choice scores 250 under column constraints. Every expert picks tokens 0 and 1. Coverage (8,8,0,…,0) leaves 14 starved.
- AVX-512F and scalar agree on 132,416 tokens and 655,280 assignments across 340 batches, zero index mismatches. Forced scalar also passed.
- Median speedups over three pinned trials range from 1.5963× to 8.2356× across 20 shapes. E=128, k=2, T=1024 took 40.564 µs/batch at 25.2438 Mtokens/s. Shared host.
- 24 tests in four isolated Python modes. Source mutants killed 176/176 each in Python, C11 -O3 and C11 ASan/UBSan. 1,110 invalid records rejected separately.
- Three isolated byte-identical evidence replays. Peak process RSS 154,652 KiB in replay, 161,172 KiB maximum observed including preliminary compiler checks, below 250 MiB.
- N0 for established matching, duality, loss and rounding results. N1 candidate for the combined witness and verification implementation. Priority unassessed.
