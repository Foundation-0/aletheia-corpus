# Maxwell certificates • 2026-12-11

- Public repository https://github.com/aska-physical/electromagnetics-maxwell-certs
- MIT 2026, main at 2fd68795f5e4d78d969db67a30036794e7f7b0f6, clean working tree.
- 81 exact and contrast records (4 Yee, 2 drift, 9 CFL, 6 Lorentz, 4 invalid speeds, 18 guide, 7 port, 20 multipole, 11 TMz).
- 43 tests passed with zero skips per mode. All 16 Python files ran directly under all three isolated modes.
- 120/120 source mutations killed (90 mismatches, 30 guard failures), 906/906 distinct corrupt files rejected.
- Exact curl-divergence, magnetic divergence change and mixed-time energy residuals all zero. Initial charge of magnitude 1 persists.
- Six steps on 3³ periodic and PEC grids conserved 41963161/2000 and 7961933/1000 respectively.
- At S=0.999 over 32 steps, divergence/energy drift was 5.72e-4/1.74e-2 in binary32, 8.74e-13/4.13e-11 in binary64 and 0/0 in Q.
- In 1D, 2D and 3D, S=1.001 gave q128 ≈ 1095080.866. The double root at S=1 gave linear growth to 257.
- Both Lorentz invariant residuals were zero through 18 transforms. Pure electric and magnetic frames verified.
- At t=999999/1000000 and gamma=1999998000001/1999999, exact I1=1 and binary64 I1=0.
- TE01 and TE20 tied at normalized squared cutoff 1. Forged splitter passivity minor −576/625.
- TMz C11 scalar, AVX2, AVX-512F and integer oracle agreed bit for bit across 11 shapes.
- Single-thread 257 × 256 × 8 sample in README, scalar/AVX2/AVX-512F 228.27×/606.80×/902.00× Python. SIMD 2.66×/3.95× scalar.
- Benchmark peak RSS 56448 KiB in that sample. Maximum observed child RSS including compilation 142044 KiB.
- SHA256SUMS verified all 31 other tracked files. Regeneration byte-identical. WEIGHTS=0, OMP_NUM_THREADS=1.
- aletheia audit-check PASS, 32 files, zero leaks, caches or bare assertions. Both isolated replay scripts passed with identical output.
- Hosted CI passed integrity and all three modes at https://github.com/aska-physical/electromagnetics-maxwell-certs/actions/runs/48922482828
