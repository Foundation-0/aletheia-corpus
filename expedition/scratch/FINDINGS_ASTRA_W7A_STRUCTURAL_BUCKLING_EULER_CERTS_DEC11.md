# Beam bending and Euler buckling verification
[Public repository](https://github.com/aska-physical/structural-buckling-euler-certs) · Apache-2.0 · clean `main`
Commit `13c25727f7fac351dd313f5dbe5b32a23e55b5dc` verified from a fresh public clone.

- 100 records across 10 families. All 36 Python tests passed in each of three isolated modes.
- 95 native cases on 23 meshes and 13 invalid calls passed. Scalar-only, address and undefined-behavior checks passed.
- 132/132 source mutants killed (118 failed identities, 14 changed records). 1,000/1,000 corruptions rejected (600 numerical, 400 structural).
- 24 beam solutions on two meshes and four supports. All 240 equilibrium residuals vanish. Unit cantilever tip values are 1/3 under point load and 1/8 under uniform load.
- All 174 Castigliano derivatives and 8 reciprocal pairs agree exactly. Forged stiffness gives unequal works 5/18 and 1/3. Two rigid modes have Kv = 0.
- 12 discrete Sturm brackets have positive LDLᵀ pivots below and one negative above, with rational Rayleigh witnesses. Two fixed–fixed elements give λ₁ = 40 and a pivot of −3/625000 at 40.000001.
- 1 ∶ 4 ∶ 8 ∶ 16 is exact for the nominal factors. The true fixed–pinned continuum load PL²/EI lies in (20.190728556, 20.190728558).
- At L/h = 1,000 the one-element full stiffness ratio is 1000003/3. Reduced thin-limit tip deflection rises from 3/4 to 16383/16384 of Euler–Bernoulli over 1 to 64 elements.
- Binary32 tip drift is 6.67% at L/h = 1,000 and 33.33% at 2,000. At 4,000 the pivot falls from 1/3 to zero.
- 180 parity trials on 32 meshes, 404,868 integers per path, zero differing bits for scalar, AVX2, AVX-512F and auto.
- At 4,095 elements scalar reached 218.57 Mnode/s, AVX2 763.16 (3.49×), AVX-512F 1,103.47 (5.05×). Medians of five single-thread samples.
- Clean full check peak RSS 138,636 KiB (135.4 MiB). OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` PASS. All 12 scripts passed all modes. Host hygiene and safety scans clean. SHA256SUMS verifies all 21 other tracked files.
