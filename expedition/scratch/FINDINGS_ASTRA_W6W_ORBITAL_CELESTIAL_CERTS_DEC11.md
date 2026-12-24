# Orbital celestial certificates

- Published [aska-physical/orbital-celestial-certs](https://github.com/aska-physical/orbital-celestial-certs) on public main, Apache-2.0.
- Commit `e1280c4a09bdde4b6e648bfea750ffa0ba5a8a18` matches the clean local tree and fresh public clone.
- Verified 106 records covering 48 conics, 4 period pairs, 8 transfers, 18 Jacobians, 4 drift witnesses, 16 equilibria and 8 lattice trajectories.
- All 37 unit tests passed per mode. Both C11 self-tests passed address and undefined-behavior sanitizers.
- Killed 172/172 source mutations and rejected 1,586/1,586 distinct corruptions.
- LRL orthogonality and norm held for 24 elliptic, 8 parabolic and 16 hyperbolic states. A doubled vector failed the norm check.
- The Hohmann transfer from 1 to 49 at unit gravitational parameter gave squared total impulse 324/1225.
- All 18 Jacobians preserved the canonical form with determinant 1. Classical Forest–Ruth–Yoshida used rational triples for ∛2. Two fourth-order schemes used only rationals.
- At ω = 1 and step 1/2, Euler area grew by 5/4 per step and energy by 390625/65536 over eight. Verlet shadow energy stayed constant.
- Gascheau–Routh gave 8 stable and 8 unstable triangular points. The threshold lies strictly between 3852/100000 and 3853/100000.
- Scalar, AVX2, AVX-512F and automatic dispatch matched Python at every one of 4,096 steps with zero differing bits.
- Pair momentum remained 58,220 ticks. A missing reaction impulse added 2 ticks. The pair law uses a periodic ring of unit springs.
- Fresh clone, ordinary isolated mode, 4,096 sites × 128 steps. AVX-512F reached 10.70× scalar C and 1,410.10× Python on harmonic sites, 10.80× and 1,624.89× on pairs.
- Clean-clone `make check` passed in 32.69 s with peak process RSS 149,880 KiB. OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check` passed. All 12 Python files passed three-mode parity with identical stdout. Zero leaks, bare assertions or bytecode caches.
- SHA256SUMS verified all 26 other tracked files. Regenerated fixtures matched byte for byte.
