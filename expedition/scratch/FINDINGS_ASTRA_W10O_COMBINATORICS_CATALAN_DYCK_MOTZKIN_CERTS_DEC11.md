# Catalan–Dyck–Motzkin verification · 2026-12-11
Public Apache-2.0 repository https://github.com/Foundation-0/combinatorics-catalan-dyck-motzkin-certs
Remote main and anonymous HTTPS clone both at `b21b3915f9aaf1e47d9e7b13684adf07afb39e1f`.
Local and fresh public `make check` PASS. Clone took 10.76 s for checks, peak RSS 138,928 KiB, OMP_NUM_THREADS=1. Temporary clone removed.
7 JSONL files, 59,505 rows. SHA256SUMS PASS. Regeneration reproduced every byte in the clean clone.
Segner and both closed forms agree through C₄₁. At n=9 each of four independent families has 4,862 objects with bijections checked through n=9.
André through n=9 covered 66,197 balanced words and 59,279 bad paths, zero collisions and omissions. Through n=8 the counts were 17,577 and 15,521.
Chung–Feller uniform through n=9. Narayana peak counts exhaustive through n=9, exact symmetric coefficients and sums through n=40.
Motzkin enumeration reached M₁₄=113,634. Both transforms and signed inversion have zero residual through n=40.
Crossing deficits at n=4 and 9 are 1 and 16,285. All 65 ballot cases with 1≤p≤10 and 0≤q≤p passed, every tie has zero strict wins.
58 matrices passed Bareiss, rational LDLᵀ and Gram checks. Catalan shifts 0,1 and Motzkin unit, shift 2 gives m+1 through m=14. Recovered C₀…C₂₇.
Binary64 LU at m=14 and 16 gave −2.7459239517525074 and 63016.794348616306 against exact 1.
Python `-I -B`, `-I -O -B`, `-I -B -W error` PASS. Strict C11, ASan and UBSan PASS.
Scalar, AVX2 and AVX-512F agreed bitwise on 524,287 masks and 32 Segner/Motzkin pairs. Native reflection replay PASS.
Rejected 79 Python faults, 10,071 C corruptions per backend, nine compiled source mutations and three corrupted reflection streams.
Public clone medians across nine trials, paths then sequence pairs. Scalar 15.301 ns/path and 7.397 ns/pair.
AVX2 4.627 ns/path (3.31×) and 4.383 ns/pair (1.69×). AVX-512F 3.620 ns/path (4.23×) and 3.664 ns/pair (2.02×).
`aletheia audit-check` PASS across 22 files. WEIGHTS=0, zero leaks, host paths, internal IDs, bare assertions, caches or warnings.
