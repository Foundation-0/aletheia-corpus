# Coding theory verification · 2026-12-11
[Public repository](https://github.com/Foundation-0/coding-theory-macwilliams-delsarte-certs) · Apache-2.0 · clean main
Remote commit [4b2fdc190c438b6a14ff862bb18e560bd8b81ce6](https://github.com/Foundation-0/coding-theory-macwilliams-delsarte-certs/commit/4b2fdc190c438b6a14ff862bb18e560bd8b81ce6)
- Local and fresh anonymous public clone `make check` PASS, OMP_NUM_THREADS=1. Temporary clone removed.
- Public clone 13.80 s, peak RSS 158,524 KiB. Regeneration byte-identical, working tree clean.
- Six JSONL files, 245 records. SHA256SUMS verified all six files and the native header.
- 11 linear codes, 13,150 words per independent traversal, four self-dual spaces, 228 MacWilliams residuals zero.
- 92 Krawtchouk matrices, 72,216 entries. Recurrence, symmetry, involution and weighted orthogonality residuals zero.
- 26 exact primal/dual LP optima, 97 classical comparisons. All 11 linear and two nonlinear examples attain their LP bounds.
- Binary (10,5) and (16,6) attain 12 and 256. Nonlinear witnesses checked on 65,680 ordered pairs.
- Ternary (11,6) has optimum 243. Shortened Golay has 132 words of weight 6, 110 of weight 9 and one zero word.
- Hamming (7,3) and extended Golay (24,8) attain 16 and 4,096. Three quinary RS examples meet Singleton.
- Binary64 sign and involution failures reproduced independently at all 17 lengths from 48 to 64.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Zero warnings.
- Strict C11, ASan and UBSan PASS on scalar, AVX2 and AVX-512F. Zero differing bits.
- Native checks cover 22 transforms, 123 dual polynomials, 10 binary spans and 10,352 binary words.
- Rejected 876 Python and 6,171 native corruptions per suite. Detected eight Python and eight C source mutations.
- Fresh clone benchmark, median of seven CPU-time samples per batch. Speedups relative to scalar in AVX2 / AVX-512F order.
- MacWilliams 3.34× / 3.02×, LP signs and evaluation 2.51× / 2.65×, enumeration and histograms 3.83× / 4.77×.
- `aletheia audit-check` PASS including separate safety and host-hygiene checks. WEIGHTS=0.
- 24 tracked text files, zero bare asserts, caches, leaks, host paths, internal IDs or model/vendor names.
