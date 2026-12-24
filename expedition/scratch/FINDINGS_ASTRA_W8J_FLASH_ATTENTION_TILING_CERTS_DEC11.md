# FlashAttention tiling certificates · 2026-12-11
[Moissanite-Labs/flash-attention-tiling-certs](https://github.com/Moissanite-Labs/flash-attention-tiling-certs) · public · Apache-2.0
Remote main `e95714e1698966502f37d427877edcd6c23211cb` matches the local commit and anonymous checkout.

- Local and fresh public clone `make check` PASS with OMP_NUM_THREADS=1. Temporary clone removed.
- Clone elapsed 19.87 s, peak RSS 136,804 KiB. Clean worktree after build cleanup.
- SHA256SUMS and regeneration PASS for 42 records in 4 JSONL files (12 attention, 11 native, 6 precision, 13 ring).
- Zero rational residual across 1,408 tile grids, 26,504 split-KV tree rows, 172 dense rows and 172 affine rows.
- Ring PASS for 80 schedules and 43,336 causal pairs. Folded rank imbalance 0 for L divisible by 2P.
- With m=L/P, contiguous peak/mean is ((2P−1)m+1)/(Pm+1), approaching (2P−1)/P as m grows.
- All 6 precision witnesses passed. Checked 64,384 rounding intervals in both signs.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F had 0 differing bits.
- Per backend, 493 cases covered 341,236 active pairs and 2,026 skipped tiles.
- Python/C PASS across 462 requests, 5,082 rows and 189,252 integers. Rejections passed 74/74 Python and 30/30 C.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error` modes with identical verification output.
- `aletheia audit-check` PASS, including separate strict replay and safety scan. WEIGHTS=0. No leaks, IDs, caches or bare asserts.

Clone medians in ms for causal N=256, d=dv=128, Br=16, Bc=32, nine rounds of three calls. Speedups use scalar.
| Stage | Scalar | AVX2 | AVX-512F |
| --- | ---: | ---: | ---: |
| Score | 1.699 | 0.616 (2.76×) | 0.502 (3.38×) |
| State | 2.461 | 0.683 (3.60×) | 0.573 (4.29×) |
| Fused | 4.203 | 1.349 (3.12×) | 1.121 (3.75×) |
