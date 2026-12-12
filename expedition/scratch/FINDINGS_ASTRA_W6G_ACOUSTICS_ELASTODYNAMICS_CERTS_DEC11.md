# Acoustics and elastodynamics certificates · 11 December 2026

- Local MIT repository on clean `main` at `25613881b8e3551c74ca7ecf2df4b68d4dd8b73b`.
- Origin targets `aska-physical/acoustics-elastodynamics-certs`. Public push awaits confirmation.
- SHA256SUMS covers all 26 other tracked files. Manifest digest `ead5d7e356c45bd2b00ea764522f57cf08e51b799ded5fe2a79dadc622824121`.
- 72 exact records cover 47 elastic pairs, 12 Rayleigh roots, 9 scattering stacks and 4 grid rollouts.
- Born and LDL agree on 40 stable and 7 obstructed stiffness cases. Christoffel is positive in 44 of 47 directions counted by case.
- Cubic (2,3,4) gives second minors −5 and −13 along (1,1,0), with transverse speed squared −1/2 at unit density.
- The squared P/S speed ratio increases throughout −1 < ν < 1/2 and exceeds 4/3, including for auxetics.
- Each Sturm count is one on (0,1). Brackets have width 2⁻⁴⁸. For ν=1/4 the root is 2−2/√3.
- All stacks conserve flux. A quarter wavelength at impedance 6 matches 4 to 9 with R=0 and T=3i/2.
- At ν=1/2−10⁻⁹ and μ=1, λ=499999999. Binary64 drift is −13.614609540 and the one-mode locking amplitude is 18/500000017.
- A hexagonal third pivot of −1/500000000 becomes +2⁻²⁶ in unpivoted binary64 Cholesky.
- All three isolated modes passed 39 tests each, killed 190/190 arithmetic mutants and rejected 9,299/9,299 distinct corruptions.
- Zero differing bits across Python, scalar C11, AVX2 and AVX-512F on 156 grid cases per path. Sanitizers passed 4,000 native stress cases.
- Five-trial medians on 259×127 cells for 12 steps gave 110.17×, 720.66× and 836.65× over Python for scalar, AVX2 and AVX-512F.
- AVX2 and AVX-512F reached 6.54× and 7.59× scalar. Native timings exclude buffer conversion and reset.
- Benchmark peak RSS 44,252 KiB. Maximum child RSS during clean build, checks and sanitizers 154,448 KiB. OMP_NUM_THREADS=1, WEIGHTS=0.
- `aletheia audit-check` passed. Explicit replay of all 15 Python files passed with identical stdout across modes, zero leaks and zero bare assertions.
