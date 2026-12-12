# Geometry of numbers certificates

[Public repository](https://github.com/Foundation-0/number-geometry-minkowski-certs) · MIT 2026 · main
Commit `4fd1319edf47ae1eb9bc1e8713fbee28566519e8`

- Verified 68 records comprising 6 root systems, 29 reductions, 20 Minkowski bodies, 5 polygons and 8 Reeve tetrahedra.
- All 49 unit tests passed per mode, including 12 native tests. Fresh public clone passed `make check` and the scalar-only build.
- Killed 153/153 source mutants and rejected 816/816 distinct corrupt records.
- A2, A3=D3, D4, E6, E7, E8 attained Hermite powers 4/3, 2, 4, 64/3, 64, 256.
- Kissing numbers were 6, 12, 24, 72, 126, 240. Verified all dual densities and 2,160 E8 vectors of squared norm 4.
- A2, D3, D4 had 6, 12, 24 Voronoi-relevant vectors across 25 nonzero parity classes.
- Open equality cubes in ranks 1–8 excluded all nonzero points. Strict cubes had 3ⁿ−1. Second-theorem ratios reached 1/n! and 1.
- All five Pick checks passed. Reeve has I=0, B=4, V=r/6 and L(t)=1+(12−r)t/6+t²+rt³/6 for every positive integer r.
- Binary64 collapsed 1/36028796750528513 to zero during orthogonalization. Two other bases lost orthogonality. Exact LLL and HKZ recovered squared minima 1, 3, 3.
- Zero differing bits across scalar, AVX2, AVX-512F and the Python oracle. Dense Gram batch of 65,539 vectors took 36.11, 13.29, 9.30 and 4769.55 ns/vector respectively.
- AVX-512F Gram throughput was 3.88× scalar and 512.58× Python. On 4,099 Babai targets it was 1.59× scalar and 3441.80× Python.
- Single-threaded benchmark peak RSS was 54,956 KiB. Fresh build and checks peaked at 140,556 KiB per child process.
- `audit-check` PASS on 21 files. All 11 Python files passed three isolated modes with identical stdout. Zero leaks, bare assertions or bytecode caches.
- All 20 payload checksums verified. Local main is clean and matches public main.
