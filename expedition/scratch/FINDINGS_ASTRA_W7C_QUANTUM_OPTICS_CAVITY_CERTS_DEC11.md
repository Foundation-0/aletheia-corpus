# Quantum optics and cavity certificates

[Public repository](https://github.com/aska-physical/quantum-optics-cavity-certs) · main · Apache-2.0
Commit `fde1f0770fdb9407950f74867053db0db08f1cf6` matches local HEAD and public main.
A fresh public clone passed `make check`, including address and undefined-behavior sanitizers.

- Both verifiers accepted all 303 records and 112 additional valid inputs.
- Inventory includes 63 splitter, 30 HOM, 48 cavity, 40 Jaynes–Cummings, 27 Airy, 72 Fock, 15 squeeze and 8 drift records.
- All 34 Python tests and 3,961 native kernel checks passed. All 10 Python files matched across three isolated modes.
- Killed 157/157 source mutations. Both verifiers rejected 4,945/4,945 distinct corruptions, including 13 coordinated forgeries.
- Balanced HOM gave (P20, P11, P02) = (1/2, 0, 1/2). Orthogonal polarizations gave P11 = 1/2. At R = 9/25, V = 288/337.
- All 48 ABCD maps had determinant 1. Of these, 16 were interior, 20 marginal and 12 unstable. Trace 14 implies spectral radius > 7.
- At g = 1, n = 3, Δ = 3 the squared splitting was 25. With κ = 5 and γ = 1, C = 1/5 and the resonant pole test was at equality.
- At R = 9/10 the Airy peak was 1 and half power occurred at sin²(φ/2) = 1/360.
- At N = 7 the top commutator was −7. At s = 2 the variances 1/16 and 1 saturated the product 1/16.
- At R = 9999/10000, exact trace 10027999/5014000 became 8388609/4194304 in binary32 and 65/32 in bf16.
- Stored determinants were 4398041245791/4398046511104 and 457/512. Both rounded maps had a real eigenvalue above 1.
- Scalar, AVX2, AVX-512F and auto each ran 205 meshes and 447 cavities. Zero differing bits across 99,716 outputs and 2,608 scales.
- Mesh speedups were 3.11× and 3.65× for AVX2 and AVX-512F. Cavity speedups were 3.89× and 4.21×.
- Single-core clean build, checks and benchmark peaked at 149,672 KiB child RSS. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` passed, also with all 10 scripts. No bare assertions, leaks or bytecode caches.
- All 24 tracked payload files passed SHA-256 verification. The manifest excludes itself. Working tree clean.
