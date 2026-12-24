# Graph planarity verification · 2026-12-11
[Foundation-0/graph-planarity-kuratowski-certs](https://github.com/Foundation-0/graph-planarity-kuratowski-certs) · PUBLIC · Apache-2.0
Remote main `5fa82d196f61125f5a229cea5149c1ceb6b5682e` matched the local commit and anonymous HTTPS clone.
Fresh public clone in `/tmp` passed `make check` in 6.50 s with OMP_NUM_THREADS=1 and peak RSS 169,284 KiB (165.32 MiB).
The clone was clean after `make clean` and was removed. Local main is clean.
Deterministic regeneration and SHA256SUMS PASS for 72 records in 5 JSONL files.
Maps total 61 with 29 spherical primals, 29 duals and 3 genus-one tori. Primals include all 5 solids, 20 triangulations and 8 bipartite planar graphs.
All 29 planar dual involutions and Eulerian/bipartite equivalences PASS.
Six subdivisions and seven minors PASS. Petersen excludes all 252 K5 branch sets by degree.
58 four-colorings, 58 five-color traces and 2 five-color swaps PASS. Fritsch verifies both tangled orders, clash (4,5) and sequential repair.
Crossing lower bounds by exact sampling are K6 ≥ 3, K7 ≥ 7, K4,4 ≥ 4 and K10 ≥ 28. Only K10 meets the dense lemma hypothesis.
Python PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. Native exports match byte for byte.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F differ by 0 bits on 1,739 graph cases and 128 maps.
Mutations rejected per run include 13,771 Python faults, 30 C faults per backend and 56 malformed streams per binary.
Median of five CPU timings on 259 order-64 graphs and 61 maps, including packing.
Scalar took 2828.2 ns/graph and 223.9 ns/map.
AVX2 took 964.2 ns/graph (2.933×) and 140.9 ns/map (1.590×).
AVX-512F took 632.4 ns/graph (4.472×) and 110.5 ns/map (2.026×).
`aletheia audit-check` PASS. Additional safety and host-hygiene scan PASS. WEIGHTS=0.
All 14 tracked files are text. Zero leaks, host paths, secrets, internal IDs, model/vendor names, bare asserts or bytecode caches found.
