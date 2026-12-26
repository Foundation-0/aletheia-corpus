# PagedAttention block-table verification · 2026-12-11
[Public Apache-2.0 repository](https://github.com/Moissanite-Labs/paged-attention-block-table-certs) · main
Remote SHA `9bb24bed857b2ab0f76356b193bac07204e82ff6` matched local HEAD and the anonymous HTTPS clone.
- Local and fresh-clone `make check` PASS with OMP_NUM_THREADS=1. Clone elapsed 13.77 s, peak RSS 189,872 KiB. Clean checkout verified and removed.
- Python 3.14.8 PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. Counts below are per replay.
- Six JSONL files, 3,936 rows. Byte regeneration and hashes PASS. Altered data rejected with and without a replacement checksum.
- SHA-256 of SHA256SUMS `fe45fa011047d3092c785e42182bd89ffe9e3013d5d0960c5f5d22a904352b41`.
- 256 layouts, 18,332 addresses and logits, 528 queries, 1,056 rational coordinates. Zero output and symbolic softmax coefficient residuals.
- 2,048 adversarial traces and 960 beam pairs. 147,605 audited events including 28,907 atomic OOM rejections and 7,871 CoW copies. Zero invariant failures.
- 264 capacity cases, 288 byte-cost cases and 18,432 forced placements. All eight alternating holes filled despite contiguous two-block OOM.
- Swap and recompute finished 1,128 requests in 120 saturated cohorts. Each request plus one block must fit alone.
- Strict C11 PASS, ASan + UBSan with leak detection PASS. Scalar, AVX2 and AVX-512F agreed on 100 private and four shared batches.
- 270,324 rows, 522,505 table entries, 214,711 scores, 228,288 value components, zero differing bits.
- Faults detected 45/45 in Python and 2,340/2,340 in C across three paths.
- Clone benchmark medians over seven rotating CPU-time samples, B=16, scalar baseline with automatic vectorization disabled.
- Attention, 128 rows and 2,852 tokens at dimension 128. Scalar 422.156 µs, AVX2 121.641 µs (3.471×), AVX-512F 97.766 µs (4.318×).
- Audit, 65,531 rows and 128,375 entries. Scalar 296.688 µs, AVX2 126.042 µs (2.354×), AVX-512F 132.458 µs (2.240×).
- `aletheia audit-check` PASS, including separate strict seeded and safety checks. WEIGHTS=0. Zero leaks, host paths, internal IDs, bare assertions, bytecode or warnings.
