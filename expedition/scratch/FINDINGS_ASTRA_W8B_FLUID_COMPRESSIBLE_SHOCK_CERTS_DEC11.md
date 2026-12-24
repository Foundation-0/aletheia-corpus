# Compressible shock certificates

Public repository [aska-physical/fluid-compressible-shock-certs](https://github.com/aska-physical/fluid-compressible-shock-certs) · main · Apache-2.0
Commit `a54d7111a656f5704dcbc4f2d06ad7d323921eca`

- Independent Python and C11 verifiers accepted 448 exact records. Of these, 132 are normal, 264 oblique, 1 expansion and 51 isentropic.
- Six Rankine–Hugoniot balances vanish exactly for all 397 jumps. The normal Prandtl product and Hugoniot adiabat hold over the rationals.
- The squared area ratio has its unique minimum at Mach 1 for γ = 5/3, 7/5 and 2.
- At γ = 7/5, Mach 1/2 → √7 conserves all fluxes but gives a powered entropy ratio of 823543/4194304 < 1.
- Forged limiting and excessive densities fail for all four gases. The 2-to-0 Burgers front pins at speed 0 under advection versus conservative speed 1.
- Binary32 loses the Mach 1 + 2⁻²⁵ pressure jump. Stored Burgers mass drifts by 51/8388608 in 1,024 steps.
- Fixed-point Burgers and γ = 2 Euler have zero component drift and 0 differing bits across scalar, AVX2, AVX-512F and Python.
- Checked 70 native trajectories and 82 Python snapshots per path, including 2,053 cells × 2,048 periodic steps per system.
- 36 tests passed. Killed 239/239 arithmetic mutants and rejected 5,471/5,471 corrupt records in both verifiers.
- Strict C11 build, address and undefined-behavior sanitizers, and 12 Python files × 3 isolated modes passed.
- One-core medians over 7 runs of 4,096 cells × 2,048 steps, in millions of cell updates/s versus scalar
  - Burgers 437.00 scalar, 1064.68 AVX2 (2.44×), 1049.49 AVX-512F (2.40×).
  - Euler 101.49 scalar, 209.13 AVX2 (2.06×), 313.36 AVX-512F (3.09×).
- Clean `make check` peak child RSS was 196,200 KiB including compilation. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` PASS. The safety scan and 25 checksums passed. The manifest excludes itself.
- A fresh anonymous clone passed all three modes. [Hosted CI](https://github.com/aska-physical/fluid-compressible-shock-certs/actions/runs/48927277294) passed the full check.
