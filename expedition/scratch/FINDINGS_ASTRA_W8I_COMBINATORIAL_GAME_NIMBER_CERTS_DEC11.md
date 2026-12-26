# Combinatorial game certificates — verification receipt
[Foundation-0/combinatorial-game-nimber-certs](https://github.com/Foundation-0/combinatorial-game-nimber-certs) · public · Apache-2.0
Remote main `f281b1bb38b370160f6398116fd635b5ce990f08` matches local HEAD and the anonymous clone.
Fresh public clone in /tmp passed `make check` with OMP_NUM_THREADS=1 in 7.56 s. Peak RSS 137,800 KiB. Clean tree confirmed and clone removed.
SHA256SUMS and byte-for-byte regeneration PASS for 10 JSONL files with 25,340 records.
74 DAGs, 7,613 vertices (2,098 P and 5,515 N), 36,838 edges and 12,518 mex witnesses.
4 products, 4,049 vertices, 25,240 edges and zero direct mex versus XOR mismatches.
67 repeated-window proofs, including 3 nonzero preperiods.
8,192 Wythoff pairs, complementary through 13,254, 255 Fibonacci cases, 16,641 board states and 99 cold positions.
First binary32 drift at 2,584 (4,180 → 4,181) and binary64 at 102,334,155 (165,580,140 → 165,580,141). Integer proofs and hardware scans agree.
Misère Nim covers 2,025 positions, 235 P, 21,708 moves and 468 changes in winning status.
1,023 stalks, 4,929 sums, 1,023 inverse pairs and 123,039 strict order checks.
Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error` with identical output and 72/72 mutations rejected per mode.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F each rejected 338/338 mutations.
2,242 external Nim and 8,718 external mex cases plus 266,689 internal per operation per backend. Zero differing bits.
Clone benchmark medians over 7 trials, 4,096 positions and 16 heaps. Speedups relative to scalar.
Nim — scalar 24.475 ns, AVX2 9.636 ns (2.540×), AVX-512F 5.054 ns (4.842×) per position.
mex — scalar 0.747 ns, AVX2 0.230 ns (3.241×), AVX-512F 0.214 ns (3.493×) per position.
`aletheia audit-check` PASS. Strict script parity and safety scan PASS. WEIGHTS=0. No bare asserts, caches, warnings, leaks, host paths, internal IDs or model/vendor names in README or code.
