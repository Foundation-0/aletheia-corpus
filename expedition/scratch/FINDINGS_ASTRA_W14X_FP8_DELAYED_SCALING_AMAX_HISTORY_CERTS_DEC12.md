# FP8 delayed scaling and amax history · 12 December 2026
[Public repository](https://github.com/Moissanite-Labs/fp8-delayed-scaling-amax-history-certs) · Apache-2.0 confirmed · WEIGHTS=0
Local, remote and anonymous clone HEAD matched `679e69e2db79fccbe0ac6f9542544fad5c280859` on main.
- Local and anonymous `OMP_NUM_THREADS=1 make check` and `aletheia audit-check .` passed, including separate three-mode oracle and clean-tree safety audits.
- All three isolated modes regenerated the same certificates and SHA256SUMS. Zero bare assertions or leaks.
- Batch SHA-256 `7c4b6513f0868156e9afd7cd96589d14037645b2efdf88213cc0f978c32eb634`.
- Both 256-code lattices, 502 signed midpoint rows, 196,613 binary32 inputs × four policies, 10,383 history steps in 21 traces, lengths 0–257.
- Exact oracle, scalar C11, AVX2 and AVX-512F agreed on every result bit. ASan and UBSan clean.
- R5 killed 19/19 Python, 16/16 rehashed certificate and 1/1 manifest mutations. Each native build killed 24/24 and rejected 62/62 invalid fixtures.
- Seven single-thread CPU-time trials of 18,874,848 conversions each. Local medians in ms were 104.287 scalar, 8.110 AVX2 (12.86×), 4.725 AVX-512F (22.07×).
- Anonymous clone medians in ms were 107.096 scalar, 8.647 AVX2 (12.39×), 4.994 AVX-512F (21.44×).
- E4M3 spike 7 → 10 overflows at margin 0 and maps exactly to 320 at margin 1. A 64-fold spike costs six bits of subnormal resolution for five subsequent steps at H=5.
- The exact nearest-even zero cutoff is 1/112. The proposed 1/56 is the first step and 3/224 survives. All 511 small entries vanish per tensor, 384/384 survive in clean 128-entry blocks with sharp error 1/17.
- Rounded reciprocal of seven changes E4M3 0x3c → 0x3d and E5M2 0x3e → 0x3f.
- Both working trees were clean after verification. The temporary anonymous clone was removed.
