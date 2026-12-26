# Finite-order verification receipt · 2026-12-11
[Foundation-0/order-theory-birkhoff-dilworth-certs](https://github.com/Foundation-0/order-theory-birkhoff-dilworth-certs) · public · Apache-2.0
Remote main `87f37ff876000cf9a72d90ba14ba6bff4bd30c11` matched the local commit and anonymous clone.
- Fresh public clone passed `make check` in 5.812 s with OMP_NUM_THREADS=1 and peak child RSS 145,424 KiB. Clean tree, temporary clone removed.
- Four deterministic JSONL files, 10,206 records. SHA256SUMS and byte regeneration PASS.
- 62 orders, 960 points, 2,035 covers, 6,870 comparisons. Zero axiom errors, closure discrepancies or Dilworth/Mirsky gaps.
- 24 tight size bounds. For product grids the slack is m(m−1) with m=min(a,b). All five equal-width ordinal sums attain equality.
- 28 Birkhoff isomorphisms, 12,203 pairs and 469,695 triples, zero failures. Across 32 lattices, 659 ideals from 6,725 subsets.
- Four obstructions with 1,118 distributive and 13 modular failures in 7,721 triples. Three invalid relations, two duality and product failures.
- 10,122 antichains (1,354 maximal, 7,392 mixed), 15 controls, 25 full layers, seven middle layers, four binary32 crossings.
- Python PASS in `-I -B`, `-I -O -B`, `-I -B -W error`. Strict C11, ASan and UBSan PASS. 58 Python mutations, 32,761 native probes, 30 corrupt streams.
- Scalar, AVX2 and AVX-512F matched all 115,162 words per engine. Zero differing bits.
- `aletheia audit-check` PASS, extended safety scan PASS, WEIGHTS=0. Zero leaks, bare assertions, bytecode, warnings or host paths.
Fresh-clone `make bench` medians over five samples in µs per sweep, with speedup against scalar.

| Kernel | Scalar | AVX2 | Speedup | AVX-512F | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: |
| closure | 50.708 | 10.189 | 4.98× | 8.647 | 5.86× |
| antichain | 1151.452 | 211.703 | 5.44× | 107.702 | 10.69× |
| chain | 548.789 | 121.467 | 4.52× | 60.170 | 9.12× |
| partition | 24.141 | 7.185 | 3.36× | 4.559 | 5.29× |
| distributive | 774.189 | 122.874 | 6.30× | 203.632 | 3.80× |
| ideal | 231.858 | 15.754 | 14.72× | 8.458 | 27.41× |
| lym | 1535.026 | 206.891 | 7.42× | 99.095 | 15.49× |
