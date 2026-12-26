# Heat diffusion certificates — verification receipt

- Published [aska-physical/heat-diffusion-cranknicolson-certs](https://github.com/aska-physical/heat-diffusion-cranknicolson-certs) on public main under Apache-2.0.
- Commit `7dec77496c34c9d78191786e0905faceff467373` matches the local and public tips. Fresh public clone passed `make check`.
- Python and C11 accepted 411/411 records (106 line FTCS, 193 rectangle FTCS, 56 BE, 56 CN).
- All 9 Python files passed all three isolated modes. Unit tests passed 38/38 per mode.
- Killed 125/125 source mutations. Both verifiers rejected 858/858 corruptions, including 376 invariant-preserving output swaps.
- FTCS preserves the prior range and mass and dissipates squared energy for nonnegative ratios summing to at most 1/2.
- At r = 3/5 the alternating mode has G = −7/5, with magnitude gain (7/5)^12 and first-step range [−1/5, 6/5].
- BE has row dominance margin 1 and zero rational residual. At r = 100 the input (1, 0) gives (101, 100)/201.
- CN contracts energy at every positive ratio. At r = 2 a Neumann impulse yields center −1/11, energy 41/121 and mass 1.
- The broken left ghost loses 1 mass unit. Binary32 drifts +19/33554432 over 4,096 steps versus zero integer drift.
- Native tests passed 2,112 trajectories and 46,768 transitions. All 497 oracle cases per dispatch path matched bit for bit.
- Dyadic fluxes truncate toward zero. Scalar, AVX2 and AVX-512F preserved mass and range over up to 4,096 steps.
- Median speedups over scalar were 2.98–4.16× for AVX2 and 5.66–8.14× for AVX-512F across four cases.
- Strict C11, scalar-only, address and undefined-behavior sanitizer checks passed. WEIGHTS=0 and OMP_NUM_THREADS=1.
- Clean build and checks peaked at 137,916 KiB individual RSS and 146,372 KiB sampled process-tree RSS.
- `aletheia audit-check` passed, including a separate 9/9 script audit. Zero leaks, bare assertions or bytecode caches.
- SHA256SUMS verified all 19 other tracked files. Git working tree clean.
