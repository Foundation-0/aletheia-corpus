# Spectral PDE certificates · 2026-12-11

- [Public repository](https://github.com/Foundation-0/spectral-pde-certs) · main · MIT 2026
- Commit `94c1a6c8880d0a0936fd87fdceb66e89f34f8386`
- 48 records comprise 13 spatial, 29 temporal, 3 Fourier–Galerkin and 3 binary64 cases. C11 independently rechecks 45 bounded proofs.
- 41 tests passed per mode. All 17 Python files passed isolated, optimized and warnings-as-errors runs with identical stdout.
- 120/120 compiled stencil mutants killed. Rejected 768/768 corrupt JSON records and 45/45 altered native proofs.
- Green identities and LDLᵀ checks gave 8 SPD operators and 4 with constant nullspace. Sturm isolation covered 84 eigenvalues in 69 cells of width 1/4096.
- Eight M-matrices passed exact inverse checks on 424 entries. Centered transport at cell Péclet 6 gave inverse entry −5/42.
- FTCS heat limits 1/2 and 1/4. At +1/1000 the squared gains were 63001/62500 and 15876/15625.
- Upwind, Lax–Friedrichs and leapfrog modal limits were |C| ≤ 1. Leapfrog has a repeated endpoint root. Twelve conditional one-step convergence bounds passed.
- Cayley U*U = I and squared norm 5/2 through 128 steps. The forged map failed isometry.
- Verlet shadow energies 15/32 and 195/128 held for 128 steps. Euler energy grew by (5/4)¹²⁸.
- Binary64 changed the heat factor to −1 − 2⁻⁵¹ and an inverse diagonal from 2⁴⁹ to −2⁵¹. Cayley squared norm drifted by 13845/2⁵² after 65,536 steps.
- Scalar, AVX2 and AVX-512F matched Python exactly across 1,560 one-step comparisons including dispatch and 135 five-step rollouts.
- Periodic 384 × 513 nine-point AVX-512F kernel measured 4.15× scalar and 759.4× Python. Including checks and copies gave 1.78× Python.
- One thread. Peak RSS was 46,324 KiB for the benchmark and 151,856 KiB for the clean build and parity run.
- `audit-check` PASS, 17/17 scripts. Source safety and host hygiene passed. WEIGHTS=0. Checksums verified for all 27 files besides the manifest.
