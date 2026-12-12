# Quadratic reciprocity and Jacobi certificates | 2026-12-11
[Public repository](https://github.com/Foundation-0/quadratic-reciprocity-jacobi-certs) · Apache-2.0 · clean main
Remote main SHA `9e3f1ad3c3f6a82788da20985cf9b8c55a87868e` matches local HEAD and anonymous clone.
Local and fresh public clone `make check` PASS. Clone removed after a clean status check.
Clone run took 32.384 s with OMP_NUM_THREADS=1 and peak child RSS 146,668 KiB.
All 8 JSONL SHA-256 checks and exact regeneration PASS, 19,381 records.
5,182 four-way Legendre records, 50 primes, 1,225 lattice pairs and 8,960 prime/lattice roots.
3,208 Jacobi records and 218 double nonresidues on 7 semiprimes, each with zero roots by CRT and exhaustive search.
164 odd composites, 36,848 units, 2,998 Euler–Jacobi liars and 1,308 strong liars.
Half-bound equality at 1729 (648/1296) and 2465 (896/1792).
13 witness chains. Miller–Rabin exposed factors in 6 Euler-liar cases. Binary64 reversed 6 Euler signs.
Python PASS in all modes `-I -B`, `-I -O -B`, `-I -B -W error`. Each rejected 149,448 record and 8 arithmetic faults.
Strict C11 and ASan+UBSan PASS. Scalar, AVX2 and AVX-512F each matched 9,365 rows and 1,500 reversed pairs with 0 differing bits.
Each native run caught 140,475 output faults. All 22 file faults and 8 compiled mutants rejected.
Clone benchmark medians in ns/row, seven trials of four batches, speedups relative to scalar.
Jacobi — scalar 169.65, AVX2 72.90 (2.327×), AVX-512F 34.46 (4.923×).
Euler and Miller–Rabin — scalar 349.25, AVX2 216.02 (1.617×), AVX-512F 134.60 (2.595×).
`aletheia audit-check` PASS, including separate three-mode and safety checks. WEIGHTS=0.
26 text files, 0 bare asserts, caches, warnings, host paths, secrets, internal IDs or model/vendor names.
