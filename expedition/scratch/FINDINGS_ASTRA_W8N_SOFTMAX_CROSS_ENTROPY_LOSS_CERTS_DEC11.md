# Softmax cross-entropy verification · 2026-12-11

[Public repository](https://github.com/Moissanite-Labs/softmax-cross-entropy-loss-certs) · Apache-2.0 · clean `main`
Remote commit `8556ca24fa06f3fcf651e7f3b3285783612b5069` matches the local and anonymous clone heads.

- Fresh public clone in `/tmp` passed `OMP_NUM_THREADS=1 make check` in 6.865 s. Peak RSS was 138,900 KiB. Clean checkout verified and clone removed.
- Both JSONL files regenerated identically. SHA256SUMS passed.
- All three Python modes passed without warnings. Flags were `-I -B`, `-I -O -B` and `-I -B -W error`.
- 64 rational rows covered 13 hard, 27 smoothed and 24 general targets. Shift, gradient, Fisher, Brier and loss identities passed.
- All 1,668 ordered merge trees and the 65,537-class stream with 257 chunks had zero residual.
- 18 masked datasets covered 215 tokens, 162 live. Bias was nonzero in 14, zero in two and undefined in two. Global scaling matched in all 17 defined cases.
- Counts (1, 3) gave bias (−1/4, 1/4). All-ignored 0/0 gave NaN. Binary16 and bfloat16 first overflow logits were 12 and 89, first zero gaps 18 and 93.
- Strict C11, ASan and UBSan passed. Scalar, AVX2 and AVX-512F each verified 5,456 tiled rows and 5,016 masked reductions with zero differing bits.
- Rejected 56/56 Python mutations and 11/11 C faults per engine (33/33 executions).
- Fresh-clone median CPU times over nine trials, with speedups against scalar on this host.
- Vocabulary · scalar 17,236.3 ns · AVX2 6,419.9 ns (2.68×) · AVX-512F 3,580.1 ns (4.81×).
- Mask reduction · scalar 41,687.5 ns · AVX2 14,843.8 ns (2.81×) · AVX-512F 10,765.6 ns (3.87×).
- `aletheia audit-check` PASS, including a separate safety and host-hygiene scan. All 13 files passed. WEIGHTS=0, host paths=0, secrets=0, internal IDs=0, model/vendor names=0, bare assertions=0, caches=0.
