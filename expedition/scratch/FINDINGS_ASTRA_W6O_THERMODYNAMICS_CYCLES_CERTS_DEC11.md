# Thermodynamic cycle certificates

[Public repository](https://github.com/aska-physical/thermodynamics-cycles-certs) · main · MIT 2026
Commit `f8c7393301bf6405d3bc47a17d9cc79438fe573c` matches the remote. Working tree clean.

- Python and independent C11 arithmetic verified 100 records (37 cycles/flows, 32 stability, 31 transport).
- All 47 tests passed per mode. All 16 Python files exited cleanly with identical stdout across three isolated modes.
- Killed 281/281 source mutants (265 Python, 16 compiled C). Rejected 2,374/2,374 distinct corruptions.
- C also rejected all 1,364 altered claims directly. Native rational suite passed 3,687 checks.
- Carnot at 600/300 K gives η = 1/2 with Sgen = 0. The η = 3/5 forgery gives Sgen = −1/3.
- At T₀ = 300, exchanger, throttle and mixer examples destroy 600, 75 and 75 units of exergy.
- Reduced vdW at (v,T) = (1,9/10) gives pᵥ = 3/5, det Hᵤ = −27/200. At (1,1), p = 1 and pᵥ = pᵥᵥ = 0.
- Near v = 1 + 10⁻⁷, exact pᵥ = 6/10000003000000225. Binary64 gives −2⁻⁵⁰.
- Onsager det L = ±10⁻¹⁶. Binary64 flips both determinant and entropy signs. A reciprocal positive case gives ZT = 25/29.
- Scalar, AVX2 and AVX-512F matched Python bitwise on 20 shapes × 12 steps. Each native build also ran 603 grids × 4 steps.
- The 512 × 256 benchmark had zero heat and charge drift and quadratic entropy gain 5,658,573,815,568,694.
- Six-step medians over five runs were 875.797 ms Python, 3.128 ms scalar, 1.023 ms AVX2 and 0.969 ms AVX-512F.
- Scalar reached 279.98× Python. AVX-512F reached 903.98× Python and 3.23× scalar.
- Peak RSS was 67.56 MiB for the benchmark and 138.02 MiB for the largest clean-check child. Single-threaded, WEIGHTS=0.
- Clean build, sanitizers and all 31 non-manifest hashes passed. `aletheia audit-check` PASS with zero leaks, caches or bare assertions.
