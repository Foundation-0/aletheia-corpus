# Graph flow and matching certificates

[Public repository](https://github.com/Foundation-0/graph-flow-matching-certs) · Apache-2.0 · clean main
Commit `3120f5c9e145cf96ef666b633a3e724b8c7c76b8`
[CI passed](https://github.com/Foundation-0/graph-flow-matching-certs/actions/runs/48924274828) and a fresh clone passed `make check`.

- 89 reproducible records across 13 kinds. All 41 unit tests passed in each of the three isolated modes.
- 119/119 source mutants killed (54 false acceptances, 65 false rejections). 1,222/1,222 distinct corruptions rejected.
- 16 max-flow proofs include diamond 46/35, dense 2249/30, layered 73/3 and 10,000,000,000,000,001.
- 5 augmentation traces include 2,048 unit steps and a 73-step rational proxy stalling below 3 against optimum 20.
- 4 feasible circulations and 4 Hoffman obstructions with excess 1/3.
- Hall has 4 perfect matchings and 4 obstructions, including 8 vertices with 3 neighbors. All 8 König equalities hold.
- 5 Tutte–Berge proofs include Petersen 5, G(11,2) 11 and the 18-vertex blossom graph 8.
- 6 fractional optima include triangle 3/2 versus 1 integral and square 2 versus 2.
- Menger has 10 edge and 9 vertex proofs, including 8 versus 1 on a shared hub.
- 10 Gomory–Hu trees certify 54 fundamental cuts and all 262 unordered pairs.
- 4 drift witnesses hide a unit gap or imbalance at 2²⁴ in binary32 and 10¹⁶ in binary64.
- C11 scalar, AVX2, AVX-512F and auto agreed on 508/508 comparisons over 127 cases. Zero differing bits and 17 binding checks passed.
- Address and undefined-behavior sanitizers passed, as did the scalar-only build.
- At 257 vertices and 50% fill, AVX2 reached 5.99× and AVX-512F 7.85× scalar throughput in the recorded run.
- Fresh-clone peak child RSS was 151,992 KiB (148.4 MiB) with OMP_NUM_THREADS=1.
- `aletheia audit-check` PASS, 19/19 scripts with identical stdout across modes, zero leaks, caches or bare assertions.
- WEIGHTS=0. SHA256SUMS verified all 31 other tracked files.
