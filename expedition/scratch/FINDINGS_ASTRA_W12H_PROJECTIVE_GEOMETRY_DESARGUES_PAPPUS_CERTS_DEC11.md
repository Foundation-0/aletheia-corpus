# Projective geometry verification · 2026-12-11
[Public repository](https://github.com/Foundation-0/projective-geometry-desargues-pappus-certs) · Apache-2.0 · main

- Remote SHA `86102d8503e036d5a00ef4a70b25dcb8ddcb8cb8` matches local and anonymous HTTPS clone.
- Local and fresh public clone `make check` PASS with OMP_NUM_THREADS=1. Clean trees verified. Temporary clone removed.
- Public run took 15.32 s. Peak RSS 168,448 KiB. Sampled process tree peak 176,488 KiB.
- Python 3 modes PASS · `-I -B` · `-I -O -B` · `-I -B -W error` · zero warnings.
- SHA-256 and byte-for-byte regeneration PASS for 7 JSONL files and 7,241 records.
- 512 ranges, 12,288 permutations, 447 six-value and 65 harmonic orbits. All 512 harmonic constructions give −1.
- Polynomial identities PASS including 1,290 Desargues terms. 2,048 direct, 2,048 converse and 2,048 Pappus cases have zero residual.
- 64 conics × 60 orders give 3,840 Pascal and 3,840 Brianchon checks. Interpolation covers 15,625 grid tuples per theorem.
- Quaternion Desargues passes. Pappus fails with residual 1−j. Bruck–Ryser excludes orders 6 and 14.
- Orders 2, 3, 4, 5, 7 pass both Gram tests. Of 252,873 complete quadrangles, 2,527 have collinear diagonals, including all 7 Fano cases.
- Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F agree on 49,152 positives and 384 strict negatives.
- Independent replay matched 1,147,584 output words with zero differing bits, covering all nine ratio chart pairs.
- Detected 397 certificate mutations, 8 Python and 2 C arithmetic mutants, 26,688 output bit flips and 3 range faults.
- Public clone kernel medians in million cases/s · scalar 57.81 · AVX2 155.90 (2.697×) · AVX-512F 220.97 (3.822×).
- `aletheia audit-check` PASS on 32 files. Extended safety and host scans PASS. WEIGHTS=0, leaks=0, bare asserts=0, bytecode caches=0.
