# Primality certificates verification receipt
Public Apache-2.0 repository [Foundation-0/primality-lucas-lehmer-pocklington-certs](https://github.com/Foundation-0/primality-lucas-lehmer-pocklington-certs)
Remote main `14e973106a79bdb3fe615f8302d921ce4cc93fad` matches local HEAD and the anonymous clone.
Seven JSONL files, 166 records. SHA256SUMS and byte-for-byte regeneration PASS.
12 Pratt roots through 128 bits, 1,653 recursive nodes, 4 partial Pocklington proofs, 5 Pépin tests.
30 Lucas–Lehmer tests, 1,688 states, 11 primes and perfect numbers, 19 composites with 48 certified factors.
95 composite exponents, 16 Carmichael numbers below 100,000, 316,664 coprime Fermat passes.
Base 2 exposes 13, and base 3 exposes the other 3. Four least strong pseudoprimes verified by exhaustive search.
Twelve-base uint64 decision uses Sorenson–Webster Thm. 1.1. Sieve 0–99,999 and 8 strong prefixes PASS per backend.
Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. No warnings or bare assertions.
Strict C11 optimized and ASan+UBSan PASS. Scalar, AVX2 and AVX-512F compared 320,742 lanes with 0 differing bits.
1,481 native fixture rows. Rejected 6,951 Python mutations, 978 native faults and 14 fixture corruptions.
Local and anonymous public-clone `make check` PASS, OMP_NUM_THREADS=1. Temporary clone removed.
Public clone 40.17 s, peak child RSS 161,092 KiB. Median of 7 CPU samples on 16,384 lanes.

| Speedup vs scalar | pow32 | mr32 | pow64 | mr64 | pock64 | korselt64 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| AVX2 | 2.40× | 2.21× | 1.47× | 1.27× | 1.72× | 1.20× |
| AVX-512F | 4.35× | 3.74× | 2.53× | 2.20× | 3.22× | 2.09× |

`aletheia audit-check` PASS, including both scripts in the extended audit. WEIGHTS=0.
25 text files. Zero host paths, secrets, internal IDs, vendor or model names, bytecode or cache artifacts.
