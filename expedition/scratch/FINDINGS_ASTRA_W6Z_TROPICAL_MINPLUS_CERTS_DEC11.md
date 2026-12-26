# Tropical min-plus certificates

[Public repository](https://github.com/Foundation-0/tropical-minplus-certs) · Apache-2.0
Local and remote `main` match at `59461c0aea5c95c08c0648d832ee7fe44f893e30`. Working tree clean.

- Verified 39 records covering 6 semiring, 4 star, 3 negative, 6 Karp, 4 eigen, 3 convex, 2 simplicial, 5 ReLU and 6 binary32 cases.
- All 50 tests passed in each of three isolated Python modes. All 11 scripts produced identical stdout across modes.
- Killed 108/108 operator faults and 967/967 altered claims. Rejected 3,841/3,841 distinct corrupt records.
- Checked 1,296 scalar triples and all 512 directed three-vertex edge patterns with fixed rational weights.
- Kleene closures satisfy D = I ⊕ A ⊗ D with feasible Johnson potentials and tight, rooted predecessor paths.
- The circuit 1 → 2 → 3 → 1 costs −7/6. Karp gives −7/18 with zero duality gap on the same graph.
- A max-plus eigenpair at 3/2 has least period 2 after 9 steps. A separate critical triangle has period 3.
- Three of five ReLU conversions use nonconstant denominators. Across 15 polynomials, 50/56 rows win strictly and 42/54 slopes are Newton vertices.
- C replay confirmed 2 ties, 2 strict flips and 2 stable controls. At (1, 2⁻²⁴), x + y − 1 rounds to 0 and loses to 2⁻²⁵.
- Scalar, AVX2, AVX-512F and automatic dispatch matched Python on 624 products and 552 closures. Zero differing bits in 229,696 output words.
- Single-thread 192² int32 min-plus GEMM speedups were 6.71× and 8.92× for AVX2 and AVX-512F. Closure reached 7.38× and 9.82× respectively.
- Saturation can change exact path costs. Exact native shortest paths require in-range intermediate sums.
- Strict C11 builds, portable fallback, address and undefined-behavior sanitizers and 17 native graph proof checks passed.
- Clean `make check` peak child RSS was 152,800 KiB (149.2 MiB). OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` passed on 24 tracked files. Source safety and host hygiene scans passed. SHA256SUMS verifies all 23 other files.
