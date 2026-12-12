# FlashDecoding Split-K merge verification • 2026-12-11
[Public repository](https://github.com/Moissanite-Labs/flash-decoding-splitk-merge-certs) · Apache-2.0
Remote `main` and clean local HEAD match at `82e48e8afacaa402aded9b8fc25adfd2503d34fc`.
- Anonymous clone in `/tmp` passed `make check` in 17.584 s with OMP_NUM_THREADS=1, peak RSS 152,096 KiB. Tree clean, clone removed.
- 5,844 JSONL records in 3 files. SHA256SUMS and byte-identical regeneration PASS. Independent on-disk corruption tests rejected 3/3.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. All 45/45 Python mutations detected per mode.
- 299 merge cases, 5,316 exhaustive labellings through N=6, 6,357 flat orders, 897 shifts, zero rational residual.
- 39,370 subset cuts certify 86,554,835 ordered trees through P=8. 15,066 path probes overall, 143 orders per P=16 layout.
- 5,376 shapes, 4,104 saturated. Of 26,880 grid points, 22,848 have <5% overhead and 22,016 use less scratch.
- The active-SM bandwidth model predicts a speedup on 15,940 points. At S=132, B=1, H=16, G=4, d=128, P=16, N=16,384 it gives 270336/34913×.
- 169 obstructions cover 144 sink cases, 15 padding cases and 10 binary32 witnesses. Native overflow, rounding and cancellation PASS.
- Strict C11, ASan and UBSan PASS on scalar, AVX2 and AVX-512F. Zero warnings and zero differing bits.
- Each path checked 14,336 queries in 43,008 folds and 26,880 geometry rows plus 10,752 boundary rows. Mutations detected 323/323 and 896/896.
- Fresh-clone CPU medians over 7 trials, scalar / AVX2 / AVX-512F. These timings cover resident batches only.
- Merge 2.892 / 0.896 / 0.499 ns per pair, with 3.23× and 5.80× scalar-relative speedups.
- Geometry 2.485 / 0.556 / 0.325 ns per row, with 4.47× and 7.65× scalar-relative speedups.
- `aletheia audit-check` PASS. Extended safety and host hygiene PASS, 3/3 scripts passed. WEIGHTS=0, zero leaks, bare asserts or bytecode caches.
