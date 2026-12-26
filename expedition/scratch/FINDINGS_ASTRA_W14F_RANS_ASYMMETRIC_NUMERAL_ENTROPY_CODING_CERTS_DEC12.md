# Exact rANS verification receipt

[Public repository](https://github.com/Moissanite-Labs/rans-asymmetric-numeral-entropy-coding-certs) · Apache-2.0 · WEIGHTS=0
Remote main `77d4dcdc458a919fc853cbacca180932ce511651` matched the local and anonymous checkouts.
- Verified 7 theorem families, 5 counterexample families and 10 complete frames using integers and exact fractions.
- Both digit widths give a framed rate below 1/4 for any ordering of exact (31, 1) or (62, 1, 1) histograms from 65,536 symbols.
- At (31, 1), 65,536 Huffman bits compare with 13,232 rANS bits in one word lane and 14,112 in sixteen lanes.
- The (15, 1) comparison exceeds 1/4. The unrescaled binary32 interval collapses at step 5. Integer rANS recovers 4,096 rare symbols.
- Scalar, AVX2 and AVX-512F matched 2,048 distinct frames and 1,665,680 transitions per path with 0 differing bits.
- Killed 43/43 Python mutations (18 source, 11 certificate, 14 frame) and 18/18 native mutations in both optimised and sanitised builds.
- Seven-trial CPU medians for 8,388,608 symbols were scalar 38,281 µs, AVX2 27,065 µs (1.41×) and AVX-512F 14,913 µs (2.57×).
- Fresh anonymous clone passed `OMP_NUM_THREADS=1 make check`, all three isolated modes, byte regeneration, SHA256SUMS, strict C11 and ASan/UBSan.
- `aletheia audit-check` passed locally and in the clone with 0 bare assertions, warnings, caches, leaks or safety findings. Temporary clone removed.
