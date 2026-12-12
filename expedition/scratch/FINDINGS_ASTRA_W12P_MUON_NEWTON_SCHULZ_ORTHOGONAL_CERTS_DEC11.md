# Muon Newton–Schulz orthogonal certificates — 2026-12-11
[Public repository](https://github.com/Moissanite-Labs/muon-newton-schulz-orthogonal-certs) · Apache-2.0
Remote main `fd11ae68e90334bdb80220d67158f9e15b86cb0f` matches local HEAD and anonymous clone.
Clean public clone in /tmp passed make check with OMP_NUM_THREADS=1. Peak child RSS was 158,052 KiB. Clone removed.
Three JSONL files, 587 records, SHA256SUMS and deterministic regeneration PASS.
Python PASS with identical stdout in -I -B, -I -O -B and -I -B -W error.
12 matrices, 48 signed SVD checks, 331 scalar points, 14 Bernstein pieces and 5 orbits. Exact residuals zero.
225 traces and 2,850 words. At 123/128 the tuned bfloat16, binary16 and binary32 drifts are −9, +6 and +1 ULP.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agree on 50,103 rows × 8 fields with zero differing bits.
All 6,428 Python corruptions per mode and 4,614 faults per native path (13,842 total) rejected.
Anonymous clone benchmark used medians of 7 samples, each 512 × 8,192 rows. Times are ns/row for maps and bounds.
Scalar 2.098 and 2.019. AVX2 0.650 (3.23×) and 1.007 (2.00×). AVX-512F 0.427 (4.91×) and 0.618 (3.27×).
aletheia audit-check PASS. Extended audit PASS with 3/3 scripts, no safety findings, leaks, bare asserts or caches.
Tracked file scan WEIGHTS=0. No host paths, secrets, internal identifiers or model/vendor names in README or code.
Cubic sign loss starts at √3, escape above √5. The 9/5 orbit goes through −27/125 to −1.
From 1/100 the cubic first exceeds 0.7 at step 11. The fifth tuned iterate is in (0.698917,0.698918).
Every tuned start in [0.01,1] enters [0.681,1.203] by step four and stays there.
